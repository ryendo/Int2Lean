import Intval2Lean.Matrix

namespace Intval2Lean.Generated.Case_sub
set_option autoImplicit false

def inputA : Boxes 2 2 :=
  ![![⟨2, (21 / 10)⟩, ⟨(-1 / 10), (1 / 10)⟩], ![⟨(-1 / 10), (1 / 10)⟩, ⟨4, (41 / 10)⟩]]
theorem inputA_valid : Valid inputA := by decide +kernel
def inputB : Boxes 2 2 :=
  ![![⟨1, 1⟩, ⟨2, 2⟩], ![⟨3, (31 / 10)⟩, ⟨1, 1⟩]]
theorem inputB_valid : Valid inputB := by decide +kernel
def output : Boxes 2 2 :=
  ![![⟨1, (11 / 10)⟩, ⟨(-21 / 10), (-19 / 10)⟩], ![⟨(-16 / 5), (-29 / 10)⟩, ⟨3, (31 / 10)⟩]]
theorem result (A : Family inputA) (B : Family inputB) :
    Encloses output (A.val - B.val) :=
  enclosed_sub (by decide +kernel) A B
#intval2lean_check result
#print axioms result
end Intval2Lean.Generated.Case_sub
