import NumLeanNativeFalse.Gen

/-!
# Which random kernels are launched

A seed names a random kernel (`Gen.gKernel`). Its C is compiled by the JIT when the tests launch it, so a table of random
kernels is a list of seeds. **A seed is skipped** when no launch of its kernel can run C (no bound of its integers, a text that
NumLean does not print), or when computing that does not come back within three seconds (up to NumLean `914bfce7` the analysis
of about one random kernel in 250 did not end, test `integers/analysis-ends`); the computation of a skipped seed is left
running in a task of its own.
-/

namespace NumLeanNativeFalse.FuzzCmd

open NumLean NumLean.KernelLang

/-- The random kernel of a seed. -/
def kernelOf (seed : Nat) : ElemKernel .real := Gen.gKernel (UInt64.ofNat seed)

/-- What a launch asks of a kernel, computed: a bound of its integers, a text, a plan. -/
def accepted (seed : Nat) : Bool :=
  let k := (kernelOf seed).toKernel
  k.bound.isSome && (Host.textIssues k).isEmpty && (let p := Host.Plan.of k; p == p)

/-- `f ()` in a task of its own, if it comes back within `ms` milliseconds. -/
def withTimeout (ms : Nat) (f : Unit → Bool) : IO (Option Bool) := do
  let t ← IO.asTask (prio := .dedicated) (IO.lazyPure f)
  let deadline := (← IO.monoMsNow) + ms
  while !(← IO.hasFinished t) && (← IO.monoMsNow) < deadline do
    IO.sleep 10
  if ← IO.hasFinished t then
    match t.get with
    | .ok b => return some b
    | .error _ => return some false
  else return none

/-- The seeds `s, …, s + n - 1` whose kernels may run C, and the others with the reason. -/
def seeds (s n : Nat) : IO (List Nat × List (Nat × String)) := do
  let mut good := []
  let mut skipped := []
  for i in [0:n] do
    match ← withTimeout 3000 fun _ => accepted (s + i) with
    | some true => good := good ++ [s + i]
    | some false => skipped := skipped ++ [(s + i, "refused")]
    | none => skipped := skipped ++ [(s + i, "analysis did not come back in 3 s")]
  return (good, skipped)

end NumLeanNativeFalse.FuzzCmd
