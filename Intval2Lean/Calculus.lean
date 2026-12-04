import Intval2Lean.Functions
import LeanCert.Engine.AD.DomainChecked

namespace Intval2Lean.Functions
open LeanCert.Core LeanCert.Engine

def derivativeCovered (e : Expr) (ρ : IntervalEnv) (idx depth : Nat) (s : Box) : Bool :=
  match evalWithDerivChecked e ρ idx ⟨depth⟩ with
  | .ok d => decide (s.lo ≤ d.der.lo ∧ d.der.hi ≤ s.hi)
  | .error _ => false

theorem partial_mem {e : Expr} {ρ : IntervalEnv} {idx depth : Nat} {s : Box}
    (ok : derivativeCovered e ρ idx depth s) {x : Nat → ℝ} (hx : envMem x ρ) :
    HasDerivAt (Expr.evalAlong e x idx) (deriv (Expr.evalAlong e x idx) (x idx)) (x idx) ∧
    s.Holds (deriv (Expr.evalAlong e x idx) (x idx)) := by
  unfold derivativeCovered at ok
  split at ok
  next d he =>
    have der := evalWithDerivChecked_der_correct e x ρ idx ⟨depth⟩ d _ (hx idx) hx he
    exact ⟨(evalWithDerivChecked_differentiableAt e x ρ idx ⟨depth⟩ d _ (hx idx) hx he).hasDerivAt,
      Box.narrow (a:=⟨d.der.lo,d.der.hi⟩) der (of_decide_eq_true ok)⟩
  next => contradiction

end Intval2Lean.Functions
