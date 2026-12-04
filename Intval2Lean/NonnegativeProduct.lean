import Intval2Lean.Matrix

namespace Intval2Lean.NonnegativeProduct

/-- For nonnegative inputs the two endpoint dot products bound every real product. -/
theorem enclosed {m n p} {a : Boxes m n} {b : Boxes n p} {c : Boxes m p}
    (ha : ∀ i k, 0 ≤ (a i k).lo) (hb : ∀ k j, 0 ≤ (b k j).lo)
    (bounds : ∀ i j, (c i j).lo ≤ ∑ k, (a i k).lo * (b k j).lo ∧
      (∑ k, (a i k).hi * (b k j).hi) ≤ (c i j).hi)
    (X : Family a) (Y : Family b) : Encloses c (X.val * Y.val) := by
  intro i j
  have hx k : (0:ℝ) ≤ (a i k).lo := by exact_mod_cast ha i k
  have hy k : (0:ℝ) ≤ (b k j).lo := by exact_mod_cast hb k j
  have lo : ((c i j).lo : ℝ) ≤ ∑ k, ((a i k).lo : ℝ) * (b k j).lo := by
    exact_mod_cast (bounds i j).1
  have hi : (∑ k, ((a i k).hi : ℝ) * (b k j).hi) ≤ (c i j).hi := by
    exact_mod_cast (bounds i j).2
  constructor
  · exact lo.trans (Finset.sum_le_sum fun k _ => mul_le_mul (X.property i k).1
      (Y.property k j).1 (hy k) ((hx k).trans (X.property i k).1))
  · exact (Finset.sum_le_sum fun k _ => mul_le_mul (X.property i k).2
      (Y.property k j).2 ((hy k).trans (Y.property k j).1)
      ((hx k).trans ((X.property i k).1.trans (X.property i k).2))).trans hi

end Intval2Lean.NonnegativeProduct
