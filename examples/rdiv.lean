import Intval2Lean.Division

namespace Intval2Lean.Generated.Case_rdiv
set_option autoImplicit false

def inputA : Boxes 2 2 :=
  ![![⟨2, (21 / 10)⟩, ⟨(-1 / 10), (1 / 10)⟩], ![⟨(-1 / 10), (1 / 10)⟩, ⟨4, (41 / 10)⟩]]
theorem inputA_valid : Valid inputA := by decide +kernel
def inputB : Boxes 2 2 :=
  ![![⟨1, 1⟩, ⟨2, 2⟩], ![⟨3, (31 / 10)⟩, ⟨1, 1⟩]]
theorem inputB_valid : Valid inputB := by decide +kernel
def precond : Rats 2 2 :=
  ![![(-10 / 51), (20 / 51)], ![(61 / 102), (-10 / 51)]]
def center : Rats 2 2 :=
  ![![(-2 / 5), (4 / 5)], ![(97 / 40), (-31 / 40)]]
def majorant : Rats 2 2 :=
  ![![1, 0], ![(1 / 102), (52 / 51)]]
def margin : ℚ :=
  (50 / 51)
def radius : Fin 2 → ℚ :=
  ![(1 / 10), (1 / 8)]
def preB : Boxes 2 2 :=
  ![![⟨1, 1⟩, ⟨0, 0⟩], ![⟨(-1 / 102), (1 / 102)⟩, ⟨(50 / 51), (52 / 51)⟩]]
def preBTerms : Terms 2 2 2 :=
  ![![![⟨(-10 / 51), (-10 / 51)⟩, ⟨(61 / 51), (61 / 51)⟩], ![⟨(20 / 51), (20 / 51)⟩, ⟨(-20 / 51), (-20 / 51)⟩]], ![![⟨(-31 / 51), (-10 / 17)⟩, ⟨(61 / 102), (61 / 102)⟩], ![⟨(20 / 17), (62 / 51)⟩, ⟨(-10 / 51), (-10 / 51)⟩]]]
def preA : Boxes 2 2 :=
  ![![⟨(-481 / 1020), (-113 / 340)⟩, ⟨(13 / 17), (43 / 51)⟩], ![⟨(121 / 51), (2521 / 1020)⟩, ⟨(-43 / 51), (-38 / 51)⟩]]
def preATerms : Terms 2 2 2 :=
  ![![![⟨(-7 / 17), (-20 / 51)⟩, ⟨(-61 / 1020), (61 / 1020)⟩], ![⟨(40 / 51), (14 / 17)⟩, ⟨(-1 / 51), (1 / 51)⟩]], ![![⟨(-1 / 51), (1 / 51)⟩, ⟨(122 / 51), (2501 / 1020)⟩], ![⟨(-2 / 51), (2 / 51)⟩, ⟨(-41 / 51), (-40 / 51)⟩]]]
def centerB : Boxes 2 2 :=
  ![![⟨(-104 / 255), (-20 / 51)⟩, ⟨(40 / 51), (208 / 255)⟩], ![⟨(9863 / 4080), (1985 / 816)⟩, ⟨(-403 / 510), (-155 / 204)⟩]]
def centerBTerms : Terms 2 2 2 :=
  ![![![⟨(-2 / 5), (-2 / 5)⟩, ⟨(-2 / 255), (2 / 255)⟩], ![⟨0, 0⟩, ⟨(40 / 51), (208 / 255)⟩]], ![![⟨(97 / 40), (97 / 40)⟩, ⟨(-31 / 4080), (31 / 4080)⟩], ![⟨0, 0⟩, ⟨(-403 / 510), (-155 / 204)⟩]]]
def residual : Boxes 2 2 :=
  ![![⟨(-27 / 340), (77 / 1020)⟩, ⟨(-13 / 255), (1 / 17)⟩], ![⟨(-49 / 816), (13 / 240)⟩, ⟨(-1 / 12), (23 / 510)⟩]]
def output : Boxes 2 2 :=
  ![![⟨(-1 / 2), (-3 / 10)⟩, ⟨(7 / 10), (9 / 10)⟩], ![⟨(23 / 10), (51 / 20)⟩, ⟨(-9 / 10), (-13 / 20)⟩]]
theorem result (A : Family inputA) (B : Family inputB) :
    B.val.det ≠ 0 ∧ Encloses output (A.val * B.val⁻¹) := by
  let R := pointFamily precond
  let X := pointFamily center
  have hC : Encloses preB (B.val * R.val) :=
    enclosed_mul preBTerms (by decide +kernel) B R
  have hA : Encloses preA (A.val * R.val) :=
    enclosed_mul preATerms (by decide +kernel) A R
  have hX : Encloses centerB (X.val * (B.val * R.val)) :=
    enclosed_mul centerBTerms (by decide +kernel) X ⟨_, hC⟩
  have hE : Encloses residual (A.val * R.val - X.val * (B.val * R.val)) :=
    enclosed_sub (P := preA) (Q := centerB) (by decide +kernel) ⟨_, hA⟩ ⟨_, hX⟩
  exact enclosed_right_div A B R.val center hC hE majorant radius margin
    (by decide +kernel) (by decide +kernel)
#intval2lean_check result
#print axioms result
end Intval2Lean.Generated.Case_rdiv
