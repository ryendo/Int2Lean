import Lean.Elab.Frontend

namespace Intval2Lean.Session
open Lean Elab Command

/-- A request starts from the immutable post-import environment. Only the
ordinary Lean frontend processes the declarations and their axiom audits. -/
private def checkBody (src file : String) (env : Environment) (opts : Options)
    (expected : Array Import) : IO Bool := do
  let ctx := Parser.mkInputContext src file
  let (header, parserState, messages) ← Parser.parseHeader ctx
  unless Elab.headerToImports header == expected do throw <| IO.userError "certificate imports changed"
  let initial := Elab.Command.mkState env messages opts
  let result ← Elab.IO.processCommands ctx parserState initial
  let mut ok := true
  for m in result.commandState.messages.toList do
    IO.eprint (← m.toString)
    if m.severity != .information then ok := false
  return ok

private def serve (file : String) (env : Environment) (opts : Options) (expected : Array Import) : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let request ← input.getLine
    if request.isEmpty || request == "stop\n" then break
    let ok ← try
      if request != "check\n" then throw <| IO.userError "unexpected kernel session request"
      checkBody (← IO.FS.readFile file) file env opts expected
    catch e =>
      IO.eprintln e
      pure false
    output.putStrLn (if ok then "accepted" else "rejected")
    output.flush

initialize prepared : IO.Ref (Option (Environment × Options)) ← IO.mkRef none

/-- Capture the same post-import environment that the Lean executable has loaded. -/
elab "#intval2lean_session" : command => do
  let env := (← getEnv).setMainModule `Certificate
  let opts := (← getOptions).setBool `Elab.async false |>.setBool `warningAsError true
  prepared.set (some (env,opts))

def run (args : List String) : IO Unit := do
  let [directory] := args | throw <| IO.userError "expected a verification directory"
  let some (env,opts) ← prepared.get | throw <| IO.userError "missing post-import environment"
  let dir := System.FilePath.mk directory
  let imports := (dir / "Imports.lean").toString
  let ctx := Parser.mkInputContext (← IO.FS.readFile imports) imports
  let (header, _, _) ← Parser.parseHeader ctx
  serve (dir / "Certificate.lean").toString env opts (Elab.headerToImports header)

end Intval2Lean.Session
