import Intval2Lean.Matrix

namespace Intval2Lean.Generated.Case_SquareProduct
set_option autoImplicit false

def inputA : Boxes 2 2 :=
  ![![⟨1, (3 / 2)⟩, ⟨0, (1 / 2)⟩], ![⟨0, (1 / 2)⟩, ⟨1, (3 / 2)⟩]]
theorem inputA_valid : Valid inputA := by decide +kernel
def inputB : Boxes 2 2 :=
  ![![⟨(-3), 3⟩, ⟨(-1), 1⟩], ![⟨(-1), 1⟩, ⟨(-3), 3⟩]]
theorem inputB_valid : Valid inputB := by decide +kernel
def termBounds : Terms 2 2 2 :=
  ![![![⟨(-9 / 2), (9 / 2)⟩, ⟨(-1 / 2), (1 / 2)⟩], ![⟨(-3 / 2), (3 / 2)⟩, ⟨(-3 / 2), (3 / 2)⟩]], ![![⟨(-3 / 2), (3 / 2)⟩, ⟨(-3 / 2), (3 / 2)⟩], ![⟨(-1 / 2), (1 / 2)⟩, ⟨(-9 / 2), (9 / 2)⟩]]]
def output : Boxes 2 2 :=
  ![![⟨(-5), 5⟩, ⟨(-3), 3⟩], ![⟨(-3), 3⟩, ⟨(-5), 5⟩]]
theorem result (A : Family inputA) (B : Family inputB) :
    Encloses output (A.val * B.val) :=
  enclosed_mul termBounds (by decide +kernel) A B
#intval2lean_check result
#print axioms result
end Intval2Lean.Generated.Case_SquareProduct
