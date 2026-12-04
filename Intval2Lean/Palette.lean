import Intval2Lean.Labels

namespace Intval2Lean.Palette

/-- Return tag zero for an absent coordinate in a sorted packed coordinate table. -/
def findTag (keys tags : String) (kw tw target : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, lo, hi =>
    if lo ≥ hi then 0 else
    let mid := (lo+hi)/2
    let key := labelAt keys kw mid
    if key=target then labelAt tags tw mid
    else if target<key then findTag keys tags kw tw target fuel lo mid
    else findTag keys tags kw tw target fuel (mid+1) hi

structure Rule (f : ℝ → ℝ → ℝ) where
  left : Box
  right : Box
  out : Box
  leftValid : left.lo ≤ left.hi
  rightValid : right.lo ≤ right.hi
  sound : ∀ x y, left.Holds x → right.Holds y → out.Holds (f x y)

def addRule (a b s : Box) (ok : a.lo ≤ a.hi ∧ b.lo ≤ b.hi ∧ Box.AddOK a b s) : Rule (·+·) :=
  ⟨a,b,s,ok.1,ok.2.1,fun _ _ hx hy => Box.holds_add hx hy ok.2.2⟩
def subRule (a b s : Box) (ok : a.lo ≤ a.hi ∧ b.lo ≤ b.hi ∧ Box.SubOK a b s) : Rule (·-·) :=
  ⟨a,b,s,ok.1,ok.2.1,fun _ _ hx hy => Box.holds_sub hx hy ok.2.2⟩

abbrev Picker (m n : Nat) (f : ℝ → ℝ → ℝ) := Fin m → Fin n → Rule f

def lhs {f} (pick : Picker m n f) : Boxes m n := fun i j => (pick i j).left
def rhs {f} (pick : Picker m n f) : Boxes m n := fun i j => (pick i j).right
def answer {f} (pick : Picker m n f) : Boxes m n := fun i j => (pick i j).out

theorem validLeft {f} (pick : Picker m n f) : Valid (lhs pick) :=
  fun i j => (pick i j).leftValid
theorem validRight {f} (pick : Picker m n f) : Valid (rhs pick) :=
  fun i j => (pick i j).rightValid

theorem enclosed_add (pick : Picker m n (·+·)) (A : Family (lhs pick)) (B : Family (rhs pick)) :
    Encloses (answer pick) (A.val + B.val) :=
  fun i j => (pick i j).sound _ _ (A.property i j) (B.property i j)

theorem enclosed_sub (pick : Picker m n (·-·)) (A : Family (lhs pick)) (B : Family (rhs pick)) :
    Encloses (answer pick) (A.val - B.val) :=
  fun i j => (pick i j).sound _ _ (A.property i j) (B.property i j)

end Intval2Lean.Palette
