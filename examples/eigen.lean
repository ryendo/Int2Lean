import Intval2Lean.Range

namespace Intval2Lean.Generated.Case_eigen
set_option autoImplicit false

def inputA : Boxes 2 2 :=
  ![![⟨2, (21 / 10)⟩, ⟨(-1 / 10), (1 / 10)⟩], ![⟨(-1 / 10), (1 / 10)⟩, ⟨4, (41 / 10)⟩]]
theorem inputA_valid : Valid inputA := by decide +kernel
def majorant : Rats 2 2 :=
  ![![(21 / 10), (1 / 10)], ![(1 / 10), (41 / 10)]]
def ranges : Fin 2 → Box :=
  ![⟨(19 / 10), (11 / 5)⟩, ⟨(39 / 10), (21 / 5)⟩]
theorem result (A : Family inputA) (t : ℝ) (h : Module.End.HasEigenvalue A.val.toLin' t) :
    ∃ i, (ranges i).Holds t :=
  real_eigen_enclosed majorant (by decide +kernel) A h
#intval2lean_check result
#print axioms result
end Intval2Lean.Generated.Case_eigen
