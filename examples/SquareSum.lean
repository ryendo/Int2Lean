import Intval2Lean.Matrix

namespace Intval2Lean.Generated.Case_SquareSum
set_option autoImplicit false

def inputA : Boxes 2 2 :=
  ![![⟨(3071 / 2048), (3073 / 2048)⟩, ⟨(5119 / 2048), (5121 / 2048)⟩], ![⟨(7167 / 2048), (7169 / 2048)⟩, ⟨(9215 / 2048), (9217 / 2048)⟩]]
theorem inputA_valid : Valid inputA := by decide +kernel
def inputB : Boxes 2 2 :=
  ![![⟨(-1 / 1024), (1 / 1024)⟩, ⟨(1023 / 2048), (1025 / 2048)⟩], ![⟨(3071 / 2048), (3073 / 2048)⟩, ⟨(3071 / 1024), (3073 / 1024)⟩]]
theorem inputB_valid : Valid inputB := by decide +kernel
def output : Boxes 2 2 :=
  ![![⟨(3069 / 2048), (3075 / 2048)⟩, ⟨(3071 / 1024), (3073 / 1024)⟩], ![⟨(5119 / 1024), (5121 / 1024)⟩, ⟨(15357 / 2048), (15363 / 2048)⟩]]
theorem result (A : Family inputA) (B : Family inputB) :
    Encloses output (A.val + B.val) :=
  enclosed_add (by decide +kernel) A B
#intval2lean_check result
#print axioms result
end Intval2Lean.Generated.Case_SquareSum
