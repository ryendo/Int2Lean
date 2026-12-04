import Intval2Lean.Spectrum

namespace Intval2Lean.Generated.Case_eigpair
set_option autoImplicit false

def inputA : Boxes 2 2 :=
  ![![⟨2, (21 / 10)⟩, ⟨(-1 / 10), (1 / 10)⟩], ![⟨(-1 / 10), (1 / 10)⟩, ⟨4, (41 / 10)⟩]]
theorem inputA_valid : Valid inputA := by decide +kernel
def lowerRoot : Box :=
  ⟨(199 / 100), (211 / 100)⟩
def upperRoot : Box :=
  ⟨(399 / 100), (411 / 100)⟩
def w1 : DetWitness :=
  ⟨⟨(-11 / 100), (-1 / 100)⟩, ⟨(-211 / 100), (-201 / 100)⟩, ⟨(201 / 10000), (2321 / 10000)⟩, ⟨(-1 / 100), (1 / 100)⟩, ⟨(101 / 10000), (2421 / 10000)⟩⟩
def w2 : DetWitness :=
  ⟨⟨(1 / 100), (11 / 100)⟩, ⟨(-199 / 100), (-189 / 100)⟩, ⟨(-2189 / 10000), (-189 / 10000)⟩, ⟨(-1 / 100), (1 / 100)⟩, ⟨(-2289 / 10000), (-89 / 10000)⟩⟩
def w3 : DetWitness :=
  ⟨⟨(189 / 100), (199 / 100)⟩, ⟨(-11 / 100), (-1 / 100)⟩, ⟨(-2189 / 10000), (-189 / 10000)⟩, ⟨(-1 / 100), (1 / 100)⟩, ⟨(-2289 / 10000), (-89 / 10000)⟩⟩
def w4 : DetWitness :=
  ⟨⟨(201 / 100), (211 / 100)⟩, ⟨(1 / 100), (11 / 100)⟩, ⟨(201 / 10000), (2321 / 10000)⟩, ⟨(-1 / 100), (1 / 100)⟩, ⟨(101 / 10000), (2421 / 10000)⟩⟩
theorem result (A : Family inputA) : TwoEigenvalues A.val lowerRoot upperRoot :=
  isolated_pair A w1 w2 w3 w4 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#intval2lean_check result
#print axioms result
end Intval2Lean.Generated.Case_eigpair
