import Intval2Lean.Reductions
import Intval2Lean.Transforms
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace Intval2Lean.Quad
open scoped Matrix.Norms.L2Operator

noncomputable def spectralNorm {m n} (A : Reals m n) : ℝ := ‖A‖

private theorem schur_sq {m n} (A : Reals m n) (v : Fin n → ℝ) {r c : ℝ}
    (hr : ∀ i, ∑ j, |A i j| ≤ r) (hc : ∀ j, ∑ i, |A i j| ≤ c) (r0 : 0 ≤ r) :
    (∑ i, (A.mulVec v i)^2) ≤ r*c * ∑ j, (v j)^2 := by
  have row i : (A.mulVec v i)^2 ≤ r * ∑ j, |A i j| *(v j)^2 := by
    apply (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (f:=fun j => |A i j|) (g:=fun j => |A i j| *(v j)^2) (r:=fun j => A i j*v j)
      (fun _ _ => abs_nonneg _) (fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
      (fun j _ => by rw [mul_pow,← mul_assoc,← sq, sq_abs])).trans
    exact mul_le_mul_of_nonneg_right (hr i) (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
  apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ => row i).trans
  rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ r0
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)

private theorem norm_sq {n} (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 v‖^2 = ∑ j, (v j)^2 := by
  simp [PiLp.norm_sq_eq_of_L2]

theorem schur_upper {m n} (A : Reals m n) (r c u : ℚ)
    (hr : ∀ i, ∑ j, |A i j| ≤ (r:ℝ)) (hc : ∀ j, ∑ i, |A i j| ≤ (c:ℝ))
    (ok : 0 ≤ r ∧ 0 ≤ u ∧ r*c ≤ u^2) : spectralNorm A ≤ u := by
  have u0 : (0:ℝ) ≤ u := by exact_mod_cast ok.2.1
  apply ContinuousLinearMap.opNorm_le_bound _ u0
  intro x
  change ‖WithLp.toLp 2 (A.mulVec (WithLp.ofLp x))‖ ≤ (u:ℝ) * ‖x‖
  apply le_of_sq_le_sq _ (mul_nonneg u0 (norm_nonneg _))
  rw [norm_sq, mul_pow]
  have e : ‖x‖^2 = ∑ j, ((WithLp.ofLp x) j)^2 := norm_sq _
  rw [e]
  exact (schur_sq A _ hr hc (by exact_mod_cast ok.1)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast ok.2.2) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem column_lower {m n} (A : Reals m n) (j : Fin n) {lo : ℚ} {s : Box}
    (h : s.Holds (∑ i, (A i j)^2)) (ok : lo ≤ 0 ∨ lo^2 ≤ s.lo) : (lo:ℝ) ≤ spectralNorm A := by
  rcases ok with h0|hl
  · exact (by exact_mod_cast h0 : (lo:ℝ) ≤ 0).trans (norm_nonneg A)
  · have op := Matrix.l2_opNorm_mulVec A (PiLp.single (β:=fun _ : Fin n => ℝ) 2 j (1:ℝ))
    change ‖WithLp.toLp 2 (A.mulVec (Pi.single j 1))‖ ≤ ‖A‖ * ‖PiLp.single (β:=fun _ : Fin n => ℝ) 2 j (1:ℝ)‖ at op
    simp only [Matrix.mulVec_single_one, PiLp.norm_single, norm_one, mul_one] at op
    have sq := pow_le_pow_left₀ (norm_nonneg _) op 2
    rw [norm_sq] at sq
    have hl' : (lo:ℝ)^2 ≤ s.lo := by exact_mod_cast hl
    exact le_of_sq_le_sq ((hl'.trans h.1).trans sq) (norm_nonneg A)

theorem spectral_nonneg {m n} (A : Reals m n) {lo : ℚ} (h : lo ≤ 0) : (lo:ℝ) ≤ spectralNorm A :=
  (by exact_mod_cast h : (lo:ℝ) ≤ 0).trans (norm_nonneg A)

theorem gram_upper {m n} (A : Reals m n) (u t : ℚ) (hu : 0 ≤ u ∧ t ≤ u^2)
    (cap : spectralNorm (A.transpose * A) ≤ (t:ℝ)) : spectralNorm A ≤ u := by
  have eq : A.conjTranspose = A.transpose := by ext; simp
  have h := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [eq] at h
  change ‖A.transpose * A‖ ≤ _ at cap
  rw [h] at cap
  have bound := cap.trans (by exact_mod_cast hu.2 : (t:ℝ) ≤ (u:ℝ)^2)
  exact le_of_sq_le_sq (by simpa [spectralNorm,pow_two] using bound) (by exact_mod_cast hu.1)

end Intval2Lean.Quad
