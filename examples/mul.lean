import Intval2Lean.Matrix

namespace Intval2Lean.Generated.Case_mul
set_option autoImplicit false

def inputA : Boxes 2 2 :=
  ![![⟨2, (21 / 10)⟩, ⟨(-1 / 10), (1 / 10)⟩], ![⟨(-1 / 10), (1 / 10)⟩, ⟨4, (41 / 10)⟩]]
theorem inputA_valid : Valid inputA := by decide +kernel
def inputB : Boxes 2 2 :=
  ![![⟨1, 1⟩, ⟨2, 2⟩], ![⟨3, (31 / 10)⟩, ⟨1, 1⟩]]
theorem inputB_valid : Valid inputB := by decide +kernel
def termBounds : Terms 2 2 2 :=
  ![![![⟨2, (21 / 10)⟩, ⟨(-31 / 100), (31 / 100)⟩], ![⟨4, (21 / 5)⟩, ⟨(-1 / 10), (1 / 10)⟩]], ![![⟨(-1 / 10), (1 / 10)⟩, ⟨12, (1271 / 100)⟩], ![⟨(-1 / 5), (1 / 5)⟩, ⟨4, (41 / 10)⟩]]]
def output : Boxes 2 2 :=
  ![![⟨(169 / 100), (241 / 100)⟩, ⟨(39 / 10), (43 / 10)⟩], ![⟨(119 / 10), (1281 / 100)⟩, ⟨(19 / 5), (43 / 10)⟩]]
theorem result (A : Family inputA) (B : Family inputB) :
    Encloses output (A.val * B.val) :=
  enclosed_mul termBounds (by decide +kernel) A B
#intval2lean_check result
#print axioms result
end Intval2Lean.Generated.Case_mul
