-- burnside-5/Burnside5/Core/TraceInput.lean
import Lean.Elab.Term

namespace Burnside5

/-!
The coset enumeration produces a *candidate* certificate, never Lean source.
Use one of six fixed arguments, without a shell or a network dependency. The
generator writes only to stdout. Its output becomes a string literal, and the
separate Lean verifier checks all the mathematical facts used below.
-/
namespace Burnside.TC
open Lean Elab Term

elab "tcTrace% " key:str : term => do
  let name := key.getString
  unless ["local", "axis", "axis2", "b", "d", "e"].contains name do
    throwError "unknown trace {name}"
  let here : System.FilePath := ← getFileName
  let source := (here.parent.getD ".") / ".." / ".." / "tools" / "trace.mjs"
  let result ← IO.Process.output { cmd := "node", args := #[source.toString, name] }
  unless result.exitCode == 0 do
    throwError "trace generation failed for {name} ({result.stderr})"
  return mkStrLit result.stdout

end Burnside.TC

end Burnside5
