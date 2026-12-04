import Intval2Lean.Positivity
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Fin.Tuple.Sort

namespace Intval2Lean.Indexed
open Matrix
open scoped MatrixOrder Matrix

variable {n : ℕ}

/-- The negative index counts multiplicity and excludes zero pivots. -/
noncomputable def negIndex (A : Reals n n) := sigNeg A.toQuadraticForm'

def congruence (A W : Reals n n) := Wᴴ * A * W

theorem neg_congruence (A W : Reals n n) (hw : IsUnit W) :
    negIndex (congruence A W) = negIndex A := by
  apply QuadraticMap.Equivalent.sigNeg_eq
  let e := W.toLinearEquiv' hw.invertible
  refine ⟨⟨e, ?_⟩⟩
  intro x
  simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply']
  change W.mulVec x ⬝ᵥ (A.mulVec (W.mulVec x)) = x ⬝ᵥ ((Wᴴ * A * W).mulVec x)
  simp only [← Matrix.mulVec_mulVec]
  rw [dotProduct_mulVec x, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.vecMul_transpose]

theorem neg_diagonal (d : Fin n → ℝ) :
    negIndex (diagonal d) = {i | d i < 0}.ncard := by
  have eq : (diagonal d).toQuadraticForm' = QuadraticMap.weightedSumSquares ℝ d := by
    ext x
    simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply']
    change x ⬝ᵥ ((diagonal d).mulVec x) = _
    simp [dotProduct, Matrix.mulVec_diagonal, QuadraticMap.weightedSumSquares_apply, mul_left_comm]
  unfold negIndex
  rw [eq, QuadraticForm.sigNeg_weightedSumSquares]

theorem neg_le_of_psd {A C : Reals n n} (h : (A-C).PosSemidef) : negIndex A ≤ negIndex C := by
  obtain ⟨V, dim, hv⟩ := exists_finrank_eq_sigNeg_and_negDef A.toQuadraticForm'
  change sigNeg A.toQuadraticForm' ≤ _
  rw [← dim]
  apply le_sigNeg_of_negDef
  intro x hx
  have ha := hv x hx
  simp only [QuadraticMap.restrict_apply, _root_.neg_apply, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply'] at ha ⊢
  change 0 < -((x : Fin n → ℝ) ⬝ᵥ (C.mulVec x))
  have hs := h.dotProduct_mulVec_nonneg (x : Fin n → ℝ)
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hs
  linarith

/-- The ordered multiset is specified by the entire characteristic determinant, including
repeated roots. Julia presents a one-based index, converted to Fin at generation time. -/
def RankedEigenvalue (A B : Reals n n) (k : Fin n) (s : Box) : Prop :=
  ∃ values : Fin n → ℝ, Monotone values ∧
    (∀ t : ℝ, (A - t • B).det = B.det * ∏ i, (values i - t)) ∧ s.Holds (values k)

/-- Use a rank certificate in an eigenpair argument without recomputing a vector. -/
theorem RankedEigenvalue.exists_eigenvector {A B : Reals n n} {k : Fin n} {s : Box}
    (h : RankedEigenvalue A B k s) :
    ∃ t : ℝ, s.Holds t ∧ ∃ x : Fin n → ℝ, x ≠ 0 ∧ A.mulVec x = t • B.mulVec x := by
  obtain ⟨v, _, factor, mem⟩ := h
  have z : (A - v k • B).det = 0 := by
    rw [factor, Finset.prod_eq_zero (Finset.mem_univ k) (sub_self (v k)), mul_zero]
  obtain ⟨x,hx,zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
  exact ⟨v k,mem,x,hx, sub_eq_zero.mp (by simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec] using zero)⟩

private theorem simultaneous {A B : Reals n n} (ha : A.IsHermitian) (hb : B.PosDef) :
    ∃ (T : Reals n n) (d : Fin n → ℝ), IsUnit T ∧
      congruence A T = diagonal d ∧ congruence B T = 1 := by
  let S := CFC.sqrt B
  have sq : S * S = B := by simpa [S, pow_two] using CFC.sq_sqrt B hb.posSemidef.nonneg
  have hu : IsUnit S := isUnit_of_mul_isUnit_left (sq.symm ▸ hb.isUnit : IsUnit (S * S))
  have hd := (Matrix.isUnit_iff_isUnit_det S).mp hu
  have sh : S.IsHermitian := (CFC.sqrt_nonneg B).posSemidef.isHermitian
  let W := S⁻¹
  have wb : congruence B W = 1 := by
    unfold congruence
    rw [show Wᴴ = W from sh.inv.eq, ← sq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul S hd,
      Matrix.one_mul, Matrix.mul_nonsing_inv S hd]
  let H := congruence A W
  have hh : H.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul W ha
  let V : Reals n n := hh.eigenvectorUnitary
  have vv : Vᴴ * V = 1 := Unitary.coe_star_mul_self hh.eigenvectorUnitary
  have vvunit : IsUnit V := isUnit_of_mul_isUnit_right (vv.symm ▸ isUnit_one)
  refine ⟨W * V, hh.eigenvalues, ?_, ?_, ?_⟩
  · exact ((Matrix.isUnit_nonsing_inv_iff).mpr hu).mul vvunit
  · have h := hh.conjStarAlgAut_star_eigenvectorUnitary
    change Vᴴ * H * V = diagonal hh.eigenvalues at h
    simpa only [congruence, H, Matrix.conjTranspose_mul, Matrix.mul_assoc] using h
  · unfold congruence
    rw [Matrix.conjTranspose_mul]
    calc _ = Vᴴ * congruence B W * V := by simp only [congruence, Matrix.mul_assoc]
         _ = 1 := by rw [wb, Matrix.mul_one, vv]

private theorem shifted {A B T : Reals n n} {d : Fin n → ℝ} (ha : congruence A T = diagonal d)
    (hb : congruence B T = 1) (t : ℝ) :
    congruence (A - t • B) T = diagonal (fun i => d i - t) := by
  calc _ = congruence A T - t • congruence B T := by
         simp [congruence, Matrix.mul_sub, Matrix.sub_mul]
       _ = _ := by
         rw [ha,hb]
         ext i j
         by_cases h : i=j <;> simp [h]

theorem ranked_of_inertia {A B : Reals n n} (ha : A.IsHermitian) (hb : B.PosDef)
    (k : Fin n) (s : Box)
    (hl : negIndex (A - (s.lo:ℝ) • B) ≤ k.val)
    (hu : negIndex ((s.hi:ℝ) • B - A) ≤ n-1-k.val) : RankedEigenvalue A B k s := by
  classical
  obtain ⟨T,d,ht,da,db⟩ := simultaneous ha hb
  let e := Tuple.sort d
  have lo : {i | d i < (s.lo:ℝ)}.ncard ≤ k.val := by
    rw [← neg_congruence _ T ht, shifted da db, neg_diagonal] at hl
    simpa only [sub_neg] using hl
  have up : {i | (s.hi:ℝ) < d i}.ncard ≤ n-1-k.val := by
    have eq : congruence ((s.hi:ℝ) • B - A) T = diagonal (fun i => (s.hi:ℝ) - d i) := by
      rw [← neg_sub A, congruence, Matrix.mul_neg, Matrix.neg_mul,
        ← congruence, shifted da db, Matrix.diagonal_neg]
      congr 1; funext i; simp
    rw [← neg_congruence _ T ht, eq, neg_diagonal] at hu
    simpa only [sub_neg] using hu
  have mono : Monotone (d ∘ e) := Tuple.monotone_sort d
  refine ⟨d ∘ e, mono, ?_, ?_, ?_⟩
  · intro t
    have h := congrArg Matrix.det (shifted da db t)
    have b := congrArg Matrix.det db
    simp only [congruence, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_one] at h b
    have perm := Equiv.prod_comp e (fun i => d i - t)
    change _ = B.det * ∏ i, (d (e i) - t)
    rw [perm, ← h]
    linear_combination -(A-t • B).det * b
  · by_contra! h
    have inj := Set.ncard_le_ncard_of_injOn (s:=Set.Iic k) (t:={i | d i < (s.lo:ℝ)})
      e (fun i hi => lt_of_le_of_lt (mono hi) h) e.injective.injOn
    rw [← Finset.coe_Iic, Set.ncard_coe_finset, Fin.card_Iic] at inj
    omega
  · by_contra! h
    have inj := Set.ncard_le_ncard_of_injOn (s:=Set.Ici k) (t:={i | (s.hi:ℝ) < d i})
      e (fun i hi => lt_of_lt_of_le h (mono hi)) e.injective.injOn
    rw [← Finset.coe_Ici, Set.ncard_coe_finset, Fin.card_Ici] at inj
    omega

end Intval2Lean.Indexed
