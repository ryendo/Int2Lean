import Intval2Lean.Matrix
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic.Linarith

namespace Intval2Lean

-- Julia supplies both the absolute-entry majorants and the final row intervals.
abbrev RangeOK {n} (P : Boxes n n) (r : Matrix (Fin n) (Fin n) ℚ) (s : Fin n → Box) :=
  ∀ i, (∀ j, (P i j).BoundedBy (r i j)) ∧
    (s i).lo ≤ (P i i).lo - ∑ j ∈ Finset.univ.erase i, r i j ∧
    (P i i).hi + ∑ j ∈ Finset.univ.erase i, r i j ≤ (s i).hi

-- Build the finite checker once, without expanding one tactic goal per matrix entry.
def rangeDecision {n : ℕ} (P : Boxes n n) (w : Rats n n) (s : Fin n → Box) : Decidable (RangeOK P w s) := by
  unfold RangeOK
  refine @Nat.decidableForallFin _ _ fun i => @instDecidableAnd _ _ ?_ ?_
  · exact @Nat.decidableForallFin _ _ fun j => Box.instDecidableBoundedBy (P i j) (w i j)
  · exact @instDecidableAnd _ _ (Rat.instDecidableLe _ _) (Rat.instDecidableLe _ _)

theorem real_eigen_enclosed {n} {P : Boxes n n} {s : Fin n → Box}
    (r : Matrix (Fin n) (Fin n) ℚ) (checked : @decide _ (rangeDecision P r s) = true)
    (A : Family P) {v : ℝ} (hv : Module.End.HasEigenvalue (Matrix.toLin' A.val) v) :
    ∃ i, (s i).Holds v := by
  have ok := @of_decide_eq_true _ (rangeDecision P r s) checked
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hv
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hi
  have hr : ∑ j ∈ Finset.univ.erase i, ‖A.val i j‖ ≤ ∑ j ∈ Finset.univ.erase i, (r i j : ℝ) := by
    apply Finset.sum_le_sum
    intro j _
    have h := (ok i).1 j
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(by exact_mod_cast h.1 : -(r i j : ℝ) ≤ (P i j).lo).trans (A.property i j).1,
      (A.property i j).2.trans (by exact_mod_cast h.2)⟩
  have hl : ((s i).lo:ℝ) ≤ (P i i).lo - ∑ j ∈ Finset.univ.erase i, (r i j:ℝ) := by
    exact_mod_cast (ok i).2.1
  have hu : (P i i).hi + (∑ j ∈ Finset.univ.erase i, (r i j:ℝ)) ≤ ((s i).hi:ℝ) := by
    exact_mod_cast (ok i).2.2
  exact ⟨i, by constructor <;> linarith [(A.property i i).1, (A.property i i).2, hi.1, hi.2]⟩

end Intval2Lean
