import Intval2Lean.Functions
import LeanCert.Validity.Bounds

namespace Intval2Lean.Functions
open LeanCert.Core LeanCert.Engine LeanCert.Validity.Integration

theorem root_checked (e : Expr) (I : IntervalRat) (depth : Nat)
    (support : e.checkADSupported) (vars : e.usesOnlyVar0)
    (ok : LeanCert.Validity.RootFinding.checkNewtonContractsCore e I ⟨depth⟩) :
    ∃! x, x ∈ I ∧ Expr.eval (fun _ => x) e = 0 := by
  have h := (Expr.checkADSupported_eq_true_iff e).mp support
  exact LeanCert.Validity.RootFinding.verify_unique_root_computable e h
    (LeanCert.Engine.Expr.usesOnlyVar0_iff_UsesOnlyVar0.mp vars) I ⟨depth⟩
    (LeanCert.Meta.exprSupportedCore_continuousOn e h.toCore
      (LeanCert.Meta.exprContinuousDomainValid_of_ExprSupported h)) ok

def integralCovered (e : Expr) (I : IntervalRat) (n : Nat) (s : Box) : Bool :=
  match integratePartitionChecked e I n with
  | some b => decide (s.lo ≤ b.lo ∧ b.hi ≤ s.hi)
  | none => false

theorem integral_checked (e : Expr) (I : IntervalRat) (n : Nat) (s : Box)
    (support : e.checkADSupported) (hn : 0 < n) (ok : integralCovered e I n s) :
    s.Holds (∫ x in (I.lo:ℝ)..(I.hi:ℝ), Expr.eval (fun _ => x) e) := by
  have h := (Expr.checkADSupported_eq_true_iff e).mp support
  unfold integralCovered at ok
  split at ok
  next b he =>
    have hInt := exprSupportedCore_intervalIntegrable e h.toCore I
      (LeanCert.Meta.exprContinuousDomainValid_of_ExprSupported h)
    exact Box.narrow (a:=⟨b.lo,b.hi⟩) (integratePartitionChecked_correct e I n hn b he hInt)
      (of_decide_eq_true ok)
  next => contradiction

end Intval2Lean.Functions
