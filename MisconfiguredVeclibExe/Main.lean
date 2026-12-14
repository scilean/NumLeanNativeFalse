import Misconfigured.Tests
import MisconfiguredVeclib

/-!
# The program `nativefalse-veclib`: one kernel compiled with `-fveclib=libmvec -fno-math-errno`, against the semantics

`nativefalse-veclib exp` prints the outcome as the runner's children do; the tests `config/veclib/*` run it.
-/

open NumLeanNativeFalse Misconfigured

def main (args : List String) : IO UInt32 := do
  match (flag_cases% MisconfiguredVeclib : List Case).find? (fun (c : Case) => some c.name == args.head?) with
  | none => IO.eprintln "usage: nativefalse-veclib <case>"; return 2
  | some c =>
    let o ← try c.run catch e => pure (Outcome.error (toString e))
    IO.println (outcomeMarker ++ o.toJson.compress)
    return 0
