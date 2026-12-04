import Intval2Lean.IndexedCertificate
import Intval2Lean.Diagonal

namespace Intval2Lean.Indexed.Diag
open Matrix Quad
open scoped Matrix

structure Entry (ordinary : Bool) where
  a : Box
  b : Box
  ok : a.lo ≤ a.hi ∧ b.lo ≤ b.hi ∧ 0 < b.lo ∧ (ordinary = true → b = ⟨1,1⟩)

variable {ordinary : Bool} {n m : ℕ}
abbrev Data (ordinary : Bool) (n : ℕ) := Fin n → Entry ordinary

def join (p : Data ordinary m) (q : Data ordinary n) : Data ordinary (m+n) :=
  fun i => Sum.elim p q (finSumFinEquiv.symm i)

def bad (s : Box) (upper : Bool) (c : Entry ordinary) : ℕ :=
  if upper then (if (scaleBox s.hi c.b).lo < c.a.hi then 1 else 0)
  else (if c.a.lo < (scaleBox s.lo c.b).hi then 1 else 0)

def Count (p : Data ordinary n) (s : Box) (l u : ℕ) :=
  (∑ i, bad s false (p i)) = l ∧ (∑ i, bad s true (p i)) = u

theorem count_fill (c : Entry ordinary) (s : Box) (l u : ℕ)
    (ok : n * bad s false c = l ∧ n * bad s true c = u) :
    Count (fun _ : Fin n => c) s l u := by simpa [Count] using ok

theorem count_join {p : Data ordinary m} {q : Data ordinary n} {s l u r v}
    (hp : Count p s l u) (hq : Count q s r v) : Count (join p q) s (l+r) (u+v) := by
  have split (b : Bool) : (∑ i, bad s b (join p q i)) =
      (∑ i, bad s b (p i)) + ∑ j, bad s b (q j) := by
    rw [← finSumFinEquiv.sum_comp (fun i => bad s b (join p q i)), Fintype.sum_sum_type]
    simp [join]
  exact ⟨by rw [split,hp.1,hq.1],by rw [split,hp.2,hq.2]⟩

def boxesA (p : Data ordinary n) := diagBoxes (fun i => (p i).a)
def boxesB (p : Data ordinary n) := diagBoxes (fun i => (p i).b)

theorem validA (p : Data ordinary n) : Valid (boxesA p) := valid_diagonal (fun i => (p i).ok.1)
theorem validB (p : Data ordinary n) : Valid (boxesB p) := valid_diagonal (fun i => (p i).ok.2.1)

def oneMember (p : Data true n) : Family (boxesB p) :=
  ⟨1, fun i j => by
    by_cases h : i=j
    · subst j; simp [boxesB,diagBoxes,Box.Holds,(p i).ok.2.2.2 rfl]
    · simp [boxesB,diagBoxes,h,Box.Holds,zeroBox]⟩

theorem diagonal_eq {v : Fin n → Box} (A : Family (diagBoxes v)) :
    A.val = diagonal (fun i => A.val i i) := by
  ext i j
  by_cases h : i=j
  · subst j; simp
  · have hz : zeroBox.Holds (A.val i j) := by simpa [diagBoxes,h] using A.property i j
    rw [Matrix.diagonal_apply_ne _ h]
    exact le_antisymm (by simpa [zeroBox] using hz.2) (by simpa [zeroBox] using hz.1)

theorem card_as_sum (f : Fin n → ℝ) :
    {i | f i < 0}.ncard = ∑ i, if f i < 0 then (1:ℕ) else 0 := by
  classical
  have eq : {i | f i < 0} = ↑(Finset.univ.filter fun i => f i < 0) := by ext; simp
  rw [eq,Set.ncard_coe_finset,Finset.card_filter]

theorem enclosed (p : Data ordinary n) (s : Box) (k : Fin n) {l u}
    (counts : Count p s l u) (bounds : l ≤ k.val ∧ u ≤ n-1-k.val)
    (A : Family (boxesA p)) (B : Family (boxesB p)) :
    B.val.PosDef ∧ RankedEigenvalue A.val B.val k s := by
  classical
  let a i := A.val i i
  let b i := B.val i i
  have da : A.val = diagonal a := diagonal_eq A
  have db : B.val = diagonal b := diagonal_eq B
  have ha i : (p i).a.Holds (a i) := by simpa [boxesA,diagBoxes,a] using A.property i i
  have hb i : (p i).b.Holds (b i) := by simpa [boxesB,diagBoxes,b] using B.property i i
  have pos : B.val.PosDef := db ▸ PosDef.diagonal (fun i => (by exact_mod_cast (p i).ok.2.2.1 : (0:ℝ)<(p i).b.lo).trans_le (hb i).1)
  refine ⟨pos, ranked_of_inertia (da ▸ isHermitian_diagonal _) pos k s ?_ ?_⟩
  all_goals
    rw [da,db, ← Matrix.diagonal_smul, Matrix.diagonal_sub, neg_diagonal]
  · apply le_trans _ (counts.1.le.trans bounds.1)
    rw [card_as_sum]
    apply Finset.sum_le_sum
    intro i _
    have hs := (scale_mem s.lo (hb i)).2
    change (if a i - (s.lo:ℝ)*b i < 0 then 1 else 0) ≤ _
    by_cases h : (p i).a.lo < (scaleBox s.lo (p i).b).hi
    · simp [bad,h]; split <;> decide
    · have hx : ((scaleBox s.lo (p i).b).hi:ℝ) ≤ (p i).a.lo := by exact_mod_cast le_of_not_gt h
      simp [bad,h,not_lt_of_ge (sub_nonneg.mpr (hs.trans (hx.trans (ha i).1)))]
  · apply le_trans _ (counts.2.le.trans bounds.2)
    rw [card_as_sum]
    apply Finset.sum_le_sum
    intro i _
    have hs := (scale_mem s.hi (hb i)).1
    change (if (s.hi:ℝ)*b i - a i < 0 then 1 else 0) ≤ _
    by_cases h : (scaleBox s.hi (p i).b).lo < (p i).a.hi
    · simp [bad,h]; split <;> decide
    · have hx : ((p i).a.hi:ℝ) ≤ (scaleBox s.hi (p i).b).lo := by exact_mod_cast le_of_not_gt h
      simp [bad,h,not_lt_of_ge (sub_nonneg.mpr (((ha i).2.trans hx).trans hs))]

end Intval2Lean.Indexed.Diag
