import Intval2Lean.IndexedDiagonal
import Intval2Lean.BandNorm

namespace Intval2Lean.Indexed.Tri
open Matrix Quad Diag
open scoped Matrix

variable {n m : ℕ} {o : Bool} {cap : ℚ}

/-- Upper and lower neighbors use the same interval. The realizations are symmetric. -/
def boxes (p : Data o n) (edge : Fin n → BandNorm.Cell cap) : Boxes n n := fun i j =>
  if i=j then (p i).a else if i.val+1=j.val then (edge i).box
  else if j.val+1=i.val then (edge j).box else zeroBox

theorem inhabited (p : Data o n) (edge : Fin n → BandNorm.Cell cap) :
    Nonempty (SymmetricFamily (boxes p edge)) := by
  apply inhabited_family
  intro i j
  by_cases same : i=j
  · subst j; simpa [boxes] using (p i).ok.1
  by_cases up : i.val+1=j.val
  · have down : j.val+1 ≠ i.val := by omega
    simpa [boxes,same,Ne.symm same,up,down] using (edge i).ok.1
  by_cases down : j.val+1=i.val
  · simpa [boxes,same,Ne.symm same,up,down] using (edge j).ok.1
  · simp [boxes,same,Ne.symm same,up,down,zeroBox]

private theorem single_sum (t : ℤ) (c : ℝ) (hc : 0 ≤ c) :
    (∑ j : Fin n, if (j.val:ℤ)=t then c else 0) ≤ c := by
  classical
  by_cases h : ∃ j : Fin n, (j.val:ℤ)=t
  · obtain ⟨j,rfl⟩ := h
    have eq (x : Fin n) : ((x.val:ℤ)=(j.val:ℤ)) ↔ x=j := by simp [Fin.ext_iff]
    simp only [eq,Finset.sum_ite_eq',Finset.mem_univ,if_true,le_refl]
  · simp only [not_exists] at h
    simpa [h] using hc

private theorem row_bound {p : Data o n} {e : Fin n → BandNorm.Cell cap}
    (A : SymmetricFamily (boxes p e)) (hc : 0 ≤ cap) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, |A.val i j| ≤ 2*(cap:ℝ) := by
  classical
  let f (j : Fin n) := (if (j.val:ℤ)=i.val+1 then (cap:ℝ) else 0) +
                        (if (j.val:ℤ)=i.val-1 then (cap:ℝ) else 0)
  have pos : (0:ℝ) ≤ cap := by exact_mod_cast hc
  have cell (j : Fin n) {x : ℝ} (h : (e j).box.Holds x) : |x| ≤ (cap:ℝ) :=
    abs_le.mpr ⟨(by exact_mod_cast (e j).ok.2.1 : -(cap:ℝ) ≤ (e j).box.lo).trans h.1,
                h.2.trans (by exact_mod_cast (e j).ok.2.2)⟩
  calc _ ≤ ∑ j ∈ Finset.univ.erase i, f j := by
         apply Finset.sum_le_sum
         intro j hj
         have ne := (Finset.mem_erase.mp hj).1.symm
         have mem := A.property.1 i j
         by_cases up : i.val+1=j.val
         · have h₁ : (j.val:ℤ)=i.val+1 := by omega
           have h₂ : (j.val:ℤ)≠i.val-1 := by omega
           dsimp only [f]; rw [if_pos h₁,if_neg h₂,add_zero]
           exact cell i (by simpa [boxes,ne,up] using mem)
         by_cases down : j.val+1=i.val
         · have h₁ : (j.val:ℤ)≠i.val+1 := by omega
           have h₂ : (j.val:ℤ)=i.val-1 := by omega
           dsimp only [f]; rw [if_neg h₁,if_pos h₂,zero_add]
           exact cell j (by simpa [boxes,ne,up,down] using mem)
         · have hz : zeroBox.Holds (A.val i j) := by simpa [boxes,ne,up,down] using mem
           have z : A.val i j=0 := le_antisymm (by simpa [zeroBox] using hz.2) (by simpa [zeroBox] using hz.1)
           simp only [z,abs_zero,f]; positivity
       _ ≤ ∑ j, f j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ..) (by intro j _ _; dsimp [f]; positivity)
       _ ≤ _ := by
         simp only [f,Finset.sum_add_distrib,two_mul]
         exact add_le_add (single_sum _ _ pos) (single_sum _ _ pos)

private theorem dominant {H : Reals n n} (symm : H.IsHermitian)
    (h : ∀ i, (∑ j ∈ Finset.univ.erase i, |H i j|) ≤ H i i) : H.PosSemidef := by
  rw [symm.posSemidef_iff_eigenvalues_nonneg]
  intro k
  have mem := symm.eigenvalues_mem_spectrum_real k
  rw [← Matrix.spectrum_toLin'] at mem
  obtain ⟨i,hg⟩ := eigenvalue_mem_ball (Module.End.HasEigenvalue.of_mem_spectrum mem)
  rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at hg
  simp only [Real.norm_eq_abs] at hg
  change (0:ℝ) ≤ symm.eigenvalues k
  linarith [h i, hg.1]

def expand (c : Entry o) (r : ℚ) (hr : 0 ≤ r) : Entry o :=
  ⟨⟨c.a.lo-r,c.a.hi+r⟩,c.b, by exact ⟨by linarith [c.ok.1],c.ok.2⟩⟩

abbrev ExpandedCount (p : Data o n) (r : ℚ) (hr : 0 ≤ r) (s : Box) (l u : ℕ) :=
  Count (fun i => expand (p i) r hr) s l u

theorem join_count {p : Data o m} {q : Data o n} {r hr s l u j k}
    (hp : ExpandedCount p r hr s l u) (hq : ExpandedCount q r hr s j k) :
    ExpandedCount (Diag.join p q) r hr s (l+j) (u+k) := by
  have eq : (fun i => expand (Diag.join p q i) r hr) =
      Diag.join (fun i => expand (p i) r hr) (fun i => expand (q i) r hr) := by
    funext i
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    cases i <;> simp [Diag.join]
  unfold ExpandedCount; rw [eq]; exact count_join hp hq

theorem enclosed {p : Data o n} (edge : Fin n → BandNorm.Cell cap) (hc : 0 ≤ cap)
    (s : Box) (k : Fin n) {l u} (counts : ExpandedCount p (2*cap) (by positivity) s l u)
    (budgets : l ≤ k.val ∧ u ≤ n-1-k.val) (A : SymmetricFamily (boxes p edge))
    (B : Family (boxesB p)) : B.val.PosDef ∧ RankedEigenvalue A.val B.val k s := by
  classical
  let a i := A.val i i
  let b i := B.val i i
  have db : B.val = diagonal b := Diag.diagonal_eq B
  have ha i : (p i).a.Holds (a i) := by simpa [boxes,a] using A.property.1 i i
  have hb i : (p i).b.Holds (b i) := by simpa [boxesB,diagBoxes,b] using B.property i i
  have pos : B.val.PosDef := db ▸ PosDef.diagonal (fun i => (by exact_mod_cast (p i).ok.2.2.1 : (0:ℝ)<(p i).b.lo).trans_le (hb i).1)
  let R : ℝ := 2*(cap:ℝ)
  have estimate (H : Reals n n) (hh : H.IsHermitian)
      (off : ∀ i j, i ≠ j → |H i j| = |A.val i j|) :
      negIndex H ≤ {i | H i i - R < 0}.ncard := by
    let w i := H i i - R
    have he : (H - diagonal w).PosSemidef := by
      apply dominant (hh.sub (isHermitian_diagonal _))
      intro i
      calc _ = ∑ j ∈ Finset.univ.erase i, |A.val i j| := by
             apply Finset.sum_congr rfl
             intro j hj
             have h := (Finset.mem_erase.mp hj).1.symm
             simpa [Matrix.sub_apply,Matrix.diagonal_apply_ne _ h] using off i j h
           _ ≤ R := row_bound A hc i
           _ = _ := by simp [w]
    simpa only [neg_diagonal] using neg_le_of_psd he
  refine ⟨pos, ranked_of_inertia A.property.2 pos k s ?_ ?_⟩
  · apply (estimate _ (A.property.2.sub (pos.isHermitian.smul (IsSelfAdjoint.all (s.lo:ℝ)))) (by
      intro i j h; simp [db,Matrix.diagonal_apply_ne _ h])).trans
    apply le_trans _ (counts.1.le.trans budgets.1)
    rw [card_as_sum]; apply Finset.sum_le_sum
    intro i _
    change (if a i - (s.lo:ℝ)*b i - R < 0 then 1 else 0) ≤ _
    have hs := (scale_mem s.lo (hb i)).2
    by_cases h : (p i).a.lo-2*cap < (scaleBox s.lo (p i).b).hi
    · simp [bad,expand,h]; split <;> decide
    · have hx : ((scaleBox s.lo (p i).b).hi:ℝ) ≤ (p i).a.lo-2*(cap:ℝ) := by exact_mod_cast le_of_not_gt h
      have z : ¬ a i - (s.lo:ℝ)*b i - R < 0 := by dsimp [R]; linarith [(ha i).1]
      simp [bad,expand,h,z]
  · apply (estimate _ ((pos.isHermitian.smul (IsSelfAdjoint.all (s.hi:ℝ))).sub A.property.2) (by
      intro i j h; simp [db,Matrix.diagonal_apply_ne _ h])).trans
    apply le_trans _ (counts.2.le.trans budgets.2)
    rw [card_as_sum]; apply Finset.sum_le_sum
    intro i _
    change (if (s.hi:ℝ)*b i - a i - R < 0 then 1 else 0) ≤ _
    have hs := (scale_mem s.hi (hb i)).1
    by_cases h : (scaleBox s.hi (p i).b).lo < (p i).a.hi+2*cap
    · simp [bad,expand,h]; split <;> decide
    · have hx : ((p i).a.hi:ℝ)+2*(cap:ℝ) ≤ (scaleBox s.hi (p i).b).lo := by exact_mod_cast le_of_not_gt h
      have z : ¬ (s.hi:ℝ)*b i - a i - R < 0 := by dsimp [R]; linarith [(ha i).2]
      simp [bad,expand,h,z]

end Intval2Lean.Indexed.Tri
