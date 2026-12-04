import Intval2Lean.Matrix

namespace Intval2Lean.Generated.Case_SquareProduct
set_option autoImplicit false

def inputA : Boxes 2 2 :=
  ![![⟨1, 2⟩, ⟨1, 1⟩], ![⟨2, 2⟩, ⟨3, 4⟩]]
theorem inputA_valid : Valid inputA := by decide +kernel
def inputB : Boxes 2 2 :=
  ![![⟨1, 1⟩, ⟨1, 1⟩], ![⟨1, 1⟩, ⟨2, 2⟩]]
theorem inputB_valid : Valid inputB := by decide +kernel
def termBounds : Terms 2 2 2 :=
  ![![![⟨1, 2⟩, ⟨1, 1⟩], ![⟨1, 2⟩, ⟨2, 2⟩]], ![![⟨2, 2⟩, ⟨3, 4⟩], ![⟨2, 2⟩, ⟨6, 8⟩]]]
def output : Boxes 2 2 :=
  ![![⟨2, 3⟩, ⟨3, 4⟩], ![⟨5, 6⟩, ⟨8, 10⟩]]
theorem result (A : Family inputA) (B : Family inputB) :
    Encloses output (A.val * B.val) :=
  enclosed_mul termBounds (by decide +kernel) A B
#intval2lean_check result
#print axioms result
end Intval2Lean.Generated.Case_SquareProduct
