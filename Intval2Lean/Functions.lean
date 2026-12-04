import Intval2Lean.Elementary
import LeanCert.Engine.Eval.Extended

namespace Intval2Lean.Functions
open LeanCert.Core LeanCert.Engine

theorem sin_unit {a s : Box} {x : ℝ} (_hx : a.Holds x)
    (ok : s.lo ≤ -1 ∧ 1 ≤ s.hi) : s.Holds (Real.sin x) :=
  Box.narrow (a:=⟨-1,1⟩) (by
    simpa [Box.Holds] using (And.intro (Real.neg_one_le_sin x) (Real.sin_le_one x))) ok

theorem cos_unit {a s : Box} {x : ℝ} (_hx : a.Holds x)
    (ok : s.lo ≤ -1 ∧ 1 ≤ s.hi) : s.Holds (Real.cos x) :=
  Box.narrow (a:=⟨-1,1⟩) (by
    simpa [Box.Holds] using (And.intro (Real.neg_one_le_cos x) (Real.cos_le_one x))) ok

def covered (e : Expr) (ρ : IntervalEnv) (depth : Nat) (s : Box) : Bool :=
  match evalIntervalTightChecked e ρ ⟨depth⟩ with
  | .ok b => decide (s.lo ≤ b.lo ∧ b.hi ≤ s.hi)
  | .error _ => false

inductive Domain where
  | nonzero | positive | nonnegative | unitOpen

def domainOK (kind : Domain) (e : Expr) (ρ : IntervalEnv) (depth : Nat) : Bool :=
  match evalIntervalTightChecked e ρ ⟨depth⟩ with
  | .error _ => false
  | .ok b => match kind with
    | .nonzero => decide (0 < b.lo ∨ b.hi < 0)
    | .positive => decide (0 < b.lo)
    | .nonnegative => decide (0 ≤ b.lo)
    | .unitOpen => decide (-1 < b.lo ∧ b.hi < 1)

theorem eval_mem {e : Expr} {ρ : IntervalEnv} {depth : Nat} {s : Box}
    (ok : covered e ρ depth s = true) {x : Nat → ℝ} (hx : envMem x ρ) :
    s.Holds (Expr.eval x e) := by
  unfold covered at ok
  split at ok
  next b he =>
    have hi := evalIntervalTightChecked_correct e ρ ⟨depth⟩ b he x hx
    exact Box.narrow (a:=⟨b.lo,b.hi⟩) hi (of_decide_eq_true ok)
  next => contradiction

def toInterval (a : Box) (h : a.lo ≤ a.hi) : IntervalRat := ⟨a.lo,a.hi,h⟩

theorem unary {e : Expr} {a s : Box} {depth : Nat} (valid : a.lo ≤ a.hi)
    (ok : covered e (fun _ => toInterval a valid) depth s) {x : ℝ} (hx : a.Holds x) :
    s.Holds (Expr.eval (fun _ => x) e) :=
  eval_mem ok (fun _ => hx)

end Intval2Lean.Functions
