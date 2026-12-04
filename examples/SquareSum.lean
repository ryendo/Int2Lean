import Intval2Lean.Matrix

namespace Intval2Lean.Generated.Case_SquareSum
set_option autoImplicit false

def inputA : Boxes 2 2 :=
  ![![⟨(3 / 2), (3379951520341557 / 2251799813685248)⟩, ⟨(5 / 2), (5631751334026805 / 2251799813685248)⟩], ![⟨(7 / 2), (7883551147712053 / 2251799813685248)⟩, ⟨(9 / 2), (5067675480698651 / 1125899906842624)⟩]]
theorem inputA_valid : Valid inputA := by decide +kernel
def inputB : Boxes 2 2 :=
  ![![⟨(-1152921504606847 / 1152921504606846976), 0⟩, ⟨(4494592428115755 / 9007199254740992), (1 / 2)⟩], ![⟨(3375447920714187 / 2251799813685248), (3 / 2)⟩, ⟨(6753147641242059 / 2251799813685248), 3⟩]]
theorem inputB_valid : Valid inputB := by decide +kernel
def output : Boxes 2 2 :=
  ![![⟨(6750895841428373 / 4503599627370496), (3379951520341557 / 2251799813685248)⟩, ⟨(3376573820621029 / 1125899906842624), (6757651240869429 / 2251799813685248)⟩], ![⟨(5628373634306277 / 1125899906842624), (5630625434119963 / 1125899906842624)⟩, ⟨(8443123401412837 / 1125899906842624), (8445375201226523 / 1125899906842624)⟩]]
theorem result (A : Family inputA) (B : Family inputB) :
    Encloses output (A.val + B.val) :=
  enclosed_add (by decide +kernel) A B
#intval2lean_check result
#print axioms result
end Intval2Lean.Generated.Case_SquareSum
