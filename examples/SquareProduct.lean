import Intval2Lean.Matrix

namespace Intval2Lean.Generated.Case_SquareProduct
set_option autoImplicit false

def inputA : Boxes 2 2 :=
  ![![⟨(5119 / 4096), (5121 / 4096)⟩, ⟨(1023 / 4096), (1025 / 4096)⟩], ![⟨(1023 / 4096), (1025 / 4096)⟩, ⟨(5119 / 4096), (5121 / 4096)⟩]]
theorem inputA_valid : Valid inputA := by decide +kernel
def inputB : Boxes 2 2 :=
  ![![⟨(-3 / 1024), (3 / 1024)⟩, ⟨(-1 / 1024), (1 / 1024)⟩], ![⟨(-1 / 1024), (1 / 1024)⟩, ⟨(-3 / 1024), (3 / 1024)⟩]]
theorem inputB_valid : Valid inputB := by decide +kernel
def termBounds : Terms 2 2 2 :=
  ![![![⟨(-15363 / 4194304), (15363 / 4194304)⟩, ⟨(-1025 / 4194304), (1025 / 4194304)⟩], ![⟨(-5121 / 4194304), (5121 / 4194304)⟩, ⟨(-3075 / 4194304), (3075 / 4194304)⟩]], ![![⟨(-3075 / 4194304), (3075 / 4194304)⟩, ⟨(-5121 / 4194304), (5121 / 4194304)⟩], ![⟨(-1025 / 4194304), (1025 / 4194304)⟩, ⟨(-15363 / 4194304), (15363 / 4194304)⟩]]]
def output : Boxes 2 2 :=
  ![![⟨(-4097 / 1048576), (4097 / 1048576)⟩, ⟨(-2049 / 1048576), (2049 / 1048576)⟩], ![⟨(-2049 / 1048576), (2049 / 1048576)⟩, ⟨(-4097 / 1048576), (4097 / 1048576)⟩]]
theorem result (A : Family inputA) (B : Family inputB) :
    Encloses output (A.val * B.val) :=
  enclosed_mul termBounds (by decide +kernel) A B
#intval2lean_check result
#print axioms result
end Intval2Lean.Generated.Case_SquareProduct
