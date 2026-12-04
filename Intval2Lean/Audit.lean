import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
/-- Fail the build if a certificate transitively depends on any extra axiom. -/
elab "#intval2lean_check " decl:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo decl
  let axioms ← collectAxioms name
  let extra := axioms.filter fun ax => !([``propext, ``Classical.choice, ``Quot.sound] : List Name).contains ax
  unless extra.isEmpty do throwError "extra axioms in {name}: {extra}"
