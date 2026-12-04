import Intval2Lean.Matrix

namespace Intval2Lean.Generated.Case_SquareSum
set_option autoImplicit false

def inputA : Boxes 2 2 :=
  ![![⟨1, 2⟩, ⟨2, 3⟩], ![⟨3, 4⟩, ⟨4, 5⟩]]
theorem inputA_valid : Valid inputA := by decide +kernel
def inputB : Boxes 2 2 :=
  ![![⟨(-1), 1⟩, ⟨0, 1⟩], ![⟨1, 2⟩, ⟨2, 4⟩]]
theorem inputB_valid : Valid inputB := by decide +kernel
def output : Boxes 2 2 :=
  ![![⟨0, 3⟩, ⟨2, 4⟩], ![⟨4, 6⟩, ⟨6, 9⟩]]
theorem result (A : Family inputA) (B : Family inputB) :
    Encloses output (A.val + B.val) :=
  enclosed_add (by decide +kernel) A B
#intval2lean_check result
#print axioms result
end Intval2Lean.Generated.Case_SquareSum
