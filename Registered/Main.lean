import NumLeanNativeFalse
import Misconfigured.Cases
import Registered.Kernels

/-!
# The program `nativefalse-registered`: the kernels of the host tests, launched with registered code

`nativefalse-registered <group>` runs the tests of one group in this process and prints one outcome, as the runner's children do. The
tests `registered/*` run it with `NUMLEAN_JIT=off`: a kernel whose code is not found is an error.
-/

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse

/-- The tests of a group, by their names. -/
def groups : List (String × List String) := [
  ("printed", ["printed/copy", "printed/integers", "printed/staged-constants", "printed/literals-beyond-range", "printed/many-arguments"]),
  ("arithmetic", ["printed/add", "printed/sub", "printed/mul", "printed/compare-min-max-abs-neg", "printed/no-contraction",
    "printed/inexact-literals", "printed/div", "printed/sqrt", "printed/exp", "printed/log", "printed/sin", "printed/cos", "printed/sin-cos"]),
  ("powers", ["powers/kernel", "powers/literals"]),
  ("integers", ["product", "difference-negation", "quotient-remainder", "min-max-compare", "loop-bounds", "index-round-trip",
    "integer-to-real", "unsigned-conversions", "unsigned-to-integer", "unsigned-to-real", "buffer-of-int32", "buffer-with-checked-range",
    "buffer-of-int64"].map ("integers/" ++ ·)),
  ("lib-ops", ["u32", "u64", "conversions", "ureal-u64", "fma", "tanh"].map ("lib-op/" ++ ·)),
  ("wide", ["config/wide/sum-loop", "config/wide/elementwise"])]

/-- The launch of `initK`: with the constant of the build its code is registered, with another it must not be found. -/
def initialize_ : IO Outcome := do
  let x : Tensor Float32 (Fin 3) := Tensor.ofFn fun i => Float32.ofNat (i.val + 1)
  let k := Registered.initK
  let o := launch p32 k ((5 : Int), ()) (AnyBuf.ofTensor x, ()) [3] (vec 3 fun _ => 0)
  let found := (o.detail.splitOn "no JIT").length == 1
  return match o with
    | .holds d => if found == (CertRoute.initC == 0) then .holds s!"constant {CertRoute.initC}: {d}"
        else .error s!"constant {CertRoute.initC}: {d}"
    | o => o

def main (args : List String) : IO UInt32 := do
  let name := args.headD ""
  let o ← try
      if name == "initialize" then initialize_
      else match groups.find? (·.1 == name) with
        | none => pure (Outcome.error s!"no group {name}")
        | some (_, names) => do
          let mut os : List (String × Outcome) := []
          for n in names do
            match hostTests.find? (·.name == n) with
            | none => os := os ++ [(n, .error "no such test")]
            | some t => os := os ++ [(n, ← t.run ())]
          let without := os.filter fun (_, o) => (o.detail.splitOn "no JIT").length > 1
          match without with
          | (n, o) :: _ => if Outcome.all os matches .refuted _ then pure (Outcome.all os) else pure (.error s!"{n} runs the semantics: {o.detail}")
          | [] => match ← Misconfigured.registeredOnly (Outcome.all os) with
            | .holds _ => pure (.holds s!"{names.length} tests with registered code")
            | o => pure o
    catch e => pure (Outcome.error (toString e))
  IO.println (outcomeMarker ++ o.toJson.compress)
  return 0
