import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Normed
import ExternalCertificates

open Intval2Lean
namespace Client

open scoped Matrix.Norms.Frobenius in
example (A : Matrix (Fin 2) (Fin 2) ℝ) (h : Encloses Intval2Lean.Batch1.Case_Frobenius.inputA A) : ‖A‖ ∈ Set.Icc (5:ℝ) 5 :=
  Intval2Lean.Batch1.Case_Frobenius.result ⟨A,h⟩

open scoped Matrix.Norms.L2Operator in
example (A : Matrix (Fin 2) (Fin 2) ℝ) (h : Encloses Intval2Lean.Batch2.Case_Spectral.inputA A) : ‖A‖ ≤ 4 :=
  (Intval2Lean.Batch2.Case_Spectral.result ⟨A,h⟩).2

example (A : Matrix (Fin 2) (Fin 2) ℝ) (h : Encloses Intval2Lean.Batch3.Case_Determinant.inputA A) : Matrix.det A = 12 :=
  le_antisymm (Intval2Lean.Batch3.Case_Determinant.result ⟨A,h⟩).2 (Intval2Lean.Batch3.Case_Determinant.result ⟨A,h⟩).1

example (A : Matrix (Fin 2) (Fin 2) ℝ) (h : Encloses Intval2Lean.Batch4.Case_Eigenvalues.inputA A) (z : ℂ)
    (hz : Module.End.HasEigenvalue (A.map Complex.ofReal).toLin' z) : |z.im| ≤ 1 := by
  apply abs_le.mpr
  simpa [Batch4.Case_Eigenvalues.output,Box.Holds] using (Batch4.Case_Eigenvalues.result ⟨A,h⟩ z hz).2
end Client
