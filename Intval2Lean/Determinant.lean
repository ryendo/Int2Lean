import Intval2Lean.Transforms
import Mathlib.LinearAlgebra.Matrix.Block

namespace Intval2Lean.Box

def mulHull (a b : Box) : Box :=
  let p := a.lo*b.lo; let q := a.lo*b.hi; let r := a.hi*b.lo; let s := a.hi*b.hi
  ⟨min (min p q) (min r s), max (max p q) (max r s)⟩
theorem mul_mem {a b : Box} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y) :
    (mulHull a b).Holds (x*y) := by
  apply holds_mul hx hy
  simp [MulOK,ContainsRat,mulHull]

def prodBoxes : (n : Nat) → (Fin n → Box) → Box
  | 0, _ => ⟨1,1⟩
  | n+1, f => mulHull (prodBoxes n (fun i => f i.castSucc)) (f (Fin.last n))
theorem prod_mem {n} (f : Fin n → Box) (x : Fin n → ℝ) (h : ∀ i, (f i).Holds (x i)) :
    (prodBoxes n f).Holds (∏ i, x i) := by
  induction n with
  | zero => simp [prodBoxes,Holds]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    exact mul_mem (ih _ _ (fun i => h i.castSucc)) (h _)

def sumBoxes {n} (f : Fin n → Box) : Box := ⟨∑ i, (f i).lo, ∑ i, (f i).hi⟩
theorem sum_mem {n} {f : Fin n → Box} {x : Fin n → ℝ} (h : ∀ i, (f i).Holds (x i)) :
    (sumBoxes f).Holds (∑ i, x i) :=
  ⟨by change ((∑ i, (f i).lo : ℚ):ℝ) ≤ _; push_cast; exact Finset.sum_le_sum fun i _ => (h i).1,
   by change _ ≤ ((∑ i, (f i).hi : ℚ):ℝ); push_cast; exact Finset.sum_le_sum fun i _ => (h i).2⟩

end Intval2Lean.Box

namespace Intval2Lean.Quad

abbrev DetCert {n} (p : Boxes n n) (s : Box) := ∀ A : Reals n n, Encloses p A → s.Holds A.det
theorem det_one {p : Boxes 1 1} : DetCert p (p 0 0) := fun A h => Matrix.det_fin_one A ▸ h 0 0

theorem det_constant (n : ℕ) (a : Box) (ok : 1 < n ∧ a.lo = a.hi) :
    DetCert (fill (m:=n) (n:=n) a) zeroBox := by
  intro A h
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have coord (k l : Fin n) : A k l = (a.lo:ℝ) := by
    have hx : a.Holds (A k l) := h k l
    exact le_antisymm (ok.2 ▸ hx.2) hx.1
  have hd : A.det = 0 := Matrix.det_zero_of_row_eq (i:=i) (j:=j) (by intro e; have := congrArg Fin.val e; simp [i,j] at this)
    (funext fun k => (coord i k).trans (coord j k).symm)
  simp [hd,zeroBox,Box.Holds]

theorem det_upper {u v} {a : Boxes u u} {b : Boxes u v} {d : Boxes v v} {l r s : Box}
    (ha : DetCert a l) (hd : DetCert d r) (ok : Box.MulOK l r s) :
    DetCert (join a b (fill zeroBox) d) s := by
  intro A h
  obtain ⟨h1,_,h3,h4⟩ := holds_parts h
  have eq : A.det = (parts A).tl.det * (parts A).br.det := by
    conv_lhs => rw [← join_parts A]
    simp only [join,Matrix.det_submatrix_equiv_self,zero_eq h3,Matrix.det_fromBlocks_zero₂₁]
  rw [eq]; exact Box.holds_mul (ha _ h1) (hd _ h4) ok

theorem det_lower {u v} {a : Boxes u u} {c : Boxes v u} {d : Boxes v v} {l r s : Box}
    (ha : DetCert a l) (hd : DetCert d r) (ok : Box.MulOK l r s) :
    DetCert (join a (fill zeroBox) c d) s := by
  intro A h
  obtain ⟨h1,h2,_,h4⟩ := holds_parts h
  have eq : A.det = (parts A).tl.det * (parts A).br.det := by
    conv_lhs => rw [← join_parts A]
    simp only [join,Matrix.det_submatrix_equiv_self,zero_eq h2,Matrix.det_fromBlocks_zero₁₂]
  rw [eq]; exact Box.holds_mul (ha _ h1) (hd _ h4) ok

def UpperBox {n} (p : Boxes n n) := ∀ i j, j < i → p i j = zeroBox
instance {n} (p : Boxes n n) : Decidable (UpperBox p) :=
  @Nat.decidableForallFin _ _ fun i => @Nat.decidableForallFin _ _ fun j =>
    inferInstanceAs (Decidable (j < i → p i j = zeroBox))

theorem upper_finish {n} (p : Boxes n n) (s : Box)
    (tri : UpperBox p)
    (ok : let r := Box.prodBoxes n fun i => p i i; s.lo ≤ r.lo ∧ r.hi ≤ s.hi) : DetCert p s := by
  intro A h
  have upper : A.IsUpperTriangular := by
    intro i j hj
    have hz := h i j; rw [tri i j hj] at hz
    exact le_antisymm (by simpa [zeroBox] using hz.2) (by simpa [zeroBox] using hz.1)
  rw [Matrix.det_of_isUpperTriangular upper]
  exact Box.narrow (Box.prod_mem _ _ fun i => h i i) ok

theorem det_elim {n} (p : Boxes n n) (k i : Fin n) (c : Box) (terms row : Fin n → Box) {s : Box}
    (ok : i ≠ k ∧ Away (p k k) ∧ Box.MulOK (p i k) ⟨(p k k).hi⁻¹,(p k k).lo⁻¹⟩ c ∧
      (row k).ContainsRat 0 ∧ ∀ j, j ≠ k → Box.MulOK c (p k j) (terms j) ∧ Box.SubOK (p i j) (terms j) (row j))
    (next : DetCert (p.updateRow i row) s) : DetCert p s := by
  intro A h
  let t := A i k / A k k
  let E := A.updateRow i (A i + (-t) • A k)
  have same : E.det = A.det := Matrix.det_updateRow_add_smul_self A ok.1 _
  rw [← same]
  apply next
  intro a j
  by_cases e : a=i
  · subst a
    simp only [E,Matrix.updateRow_self,Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_mul,← sub_eq_add_neg]
    by_cases z : j=k
    · subst j
      have nz : A k k ≠ 0 := by
        obtain pos|neg := ok.2.1
        · exact ne_of_gt ((by exact_mod_cast pos : (0:ℝ)<(p k k).lo).trans_le (h k k).1)
        · exact ne_of_lt ((h k k).2.trans_lt (by exact_mod_cast neg))
      simp [t,div_mul_cancel₀ _ nz,Box.Holds] at *
      exact_mod_cast ok.2.2.2.1
    · exact Box.holds_sub (h i j) (Box.holds_mul (Box.divide (h i k) (h k k) ⟨ok.2.1,ok.2.2.1⟩)
        (h k j) (ok.2.2.2.2 j z).1) (ok.2.2.2.2 j z).2
  · simpa only [E,Matrix.updateRow_ne e] using h a j

theorem det_swap {n} (p : Boxes n n) (i j : Fin n) {a s : Box} (ne : i ≠ j)
    (next : DetCert (p.submatrix (Equiv.swap i j) id) a) (ok : s.lo ≤ -a.hi ∧ -a.lo ≤ s.hi) :
    DetCert p s := by
  intro A h
  have ht := next (A.submatrix (Equiv.swap i j) id) (fun x y => h _ _)
  rw [Matrix.det_permute,Equiv.Perm.sign_swap ne] at ht
  simpa using Box.negative ht ok

def laplace : (n : Nat) → Boxes n n → Box
  | 0, _ => ⟨1,1⟩
  | n+1,p => Box.sumBoxes fun j => Box.mulHull
      (Box.mulHull ⟨(-1)^j.val,(-1)^j.val⟩ (p 0 j)) (laplace n (p.submatrix Fin.succ j.succAbove))

theorem laplace_mem {n} (p : Boxes n n) : DetCert p (laplace n p) := by
  intro A h
  induction n with
  | zero => simp [laplace,Matrix.det_isEmpty,Box.Holds]
  | succ n ih =>
    rw [Matrix.det_succ_row_zero]
    apply Box.sum_mem
    intro j
    apply Box.mul_mem _ (ih _ _ (fun i k => h i.succ (j.succAbove k)))
    apply Box.mul_mem _ (h 0 j)
    simp [Box.Holds]

end Intval2Lean.Quad
