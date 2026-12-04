import Intval2Lean.Reductions
import Mathlib.Analysis.Matrix.Normed

namespace Intval2Lean.Quad

open scoped Matrix.Norms.Frobenius in
theorem frobenius_eq_norm {m n} (A : Reals m n) : frobenius A = ‖A‖ := by
  rw [Matrix.frobenius_norm_def]
  simp [frobenius, Real.sqrt_eq_rpow]

open scoped Matrix.Norms.Operator in
theorem infinityNorm_eq_norm {m n} [NeZero m] (A : Reals m n) : infinityNorm A = ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  unfold infinityNorm maxEntry
  apply le_antisymm
  · apply Finset.sup'_le
    intro ij _
    have h := Finset.le_sup (f:=fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ ij.1)
    simpa only [NNReal.coe_sum, coe_nnnorm, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr h
  · obtain ⟨i,_,eq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => ∑ j, ‖A i j‖₊)
    rw [eq]
    simpa only [NNReal.coe_sum, coe_nnnorm, Real.norm_eq_abs] using (Finset.le_sup' (s:=Finset.univ)
      (f:=fun ij : Fin m × Fin 1 => ∑ j, |A ij.1 j|) (b:=(i,0)) (by simp))

open scoped Matrix.Norms.Operator in
theorem oneNorm_eq_norm_transpose {m n} [NeZero n] (A : Reals m n) : oneNorm A = ‖A.transpose‖ := by
  rw [← infinityNorm_eq_norm]
  unfold oneNorm infinityNorm maxEntry
  apply le_antisymm
  · apply Finset.sup'_le
    intro ij _
    exact Finset.le_sup' (f:=fun ji : Fin n × Fin 1 => ∑ i, |A.transpose ji.1 i|) (b:=(ij.2,0)) (by simp)
  · apply Finset.sup'_le
    intro ji _
    exact Finset.le_sup' (f:=fun ij : Fin 1 × Fin n => ∑ i, |A i ij.2|) (b:=(0,ji.1)) (by simp)

open scoped Matrix.Norms.Elementwise in
theorem maxAbs_eq_norm {m n} [NeZero m] [NeZero n] (A : Reals m n) :
    maxEntry (absEntries A) = ‖A‖ := by
  have bound (i : Fin m) (j : Fin n) : |A i j| ≤ maxEntry (absEntries A) :=
    Finset.le_sup' (f:=fun ij : Fin m × Fin n => |A ij.1 ij.2|) (b:=(i,j)) (by simp)
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun ij _ => by simpa only [Real.norm_eq_abs] using
      (Matrix.norm_entry_le_entrywise_sup_norm A (i:=ij.1) (j:=ij.2))
  · exact (Matrix.norm_le_iff ((abs_nonneg _).trans (bound 0 0))).2 fun i j => by
      simpa only [Real.norm_eq_abs] using bound i j

theorem entrySum_eq_L1 {m n} (A : Reals m n) :
    (∑ i, ∑ j, |A i j|) = ‖WithLp.toLp 1 (fun ij : Fin m × Fin n => A ij.1 ij.2)‖ := by
  rw [PiLp.norm_eq_of_L1, Fintype.sum_prod_type]
  simp [Real.norm_eq_abs]

end Intval2Lean.Quad
