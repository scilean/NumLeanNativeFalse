import NumLeanNativeFalse.Gen
import NumLean.Kernel.Host.Extern.Attr

/-!
# `fuzz_kernels`: random kernels compiled when the module is compiled

The C of a kernel exists only if a constant is tagged `@[kernel_extern]` when its module is compiled, so random
kernels are made then, not when the tests run. `fuzz_kernels T s n` declares, for every seed `s, …, s + n - 1`,

```lean
@[kernel_extern] def T.k<seed> : ElemKernel .real := Gen.gKernel <seed>
```

and `T : List ((s : Nat) × Host.Code (Gen.gKernel s.toUInt64).toKernel Float32)`, the table of their compiled code
at `Float32` (and `T.f64` at `Float64`), and `T.skipped : List (Nat × String)`, the seeds not compiled and why.

**A seed is skipped** when the attribute would refuse its kernel (no bound of its integers, a text it does not
print), or when computing that does not come back within three seconds: the attribute computes the bound of a
kernel when the module is compiled, and for about one random kernel in 250 the analysis does not end (test
`integers/analysis-ends`). The computation of a skipped seed is left running in a task of its own until the
compiler exits.
-/

namespace NumLeanNativeFalse.FuzzCmd

open Lean Elab Command NumLean NumLean.KernelLang

/-- What the attribute asks of a kernel, computed: a bound of its integers, a text, a plan. -/
def accepted (seed : Nat) : Bool :=
  let k := (Gen.gKernel seed.toUInt64).toKernel
  k.bound.isSome && (Host.textIssues k).isEmpty && (let p := Host.Plan.of k; p.same p)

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

syntax (name := fuzzKernels) "fuzz_kernels " ident num num : command

@[command_elab fuzzKernels] def elabFuzzKernels : CommandElab
  | `(fuzz_kernels $tbl:ident $s:num $n:num) => do
    let mut e32 : Array Term := #[]
    let mut e64 : Array Term := #[]
    let mut skipped : Array Term := #[]
    for i in [0:n.getNat] do
      let seed := s.getNat + i
      match ← liftIO (withTimeout 3000 fun _ => accepted seed) with
      | some true =>
        let base := tbl.getId ++ Name.mkSimple s!"k{seed}"
        let nm := mkIdent base
        let lit := Syntax.mkNumLit (toString seed)
        elabCommand (← `(@[kernel_extern] def $nm : ElemKernel .real := Gen.gKernel (UInt64.ofNat $lit)))
        e32 := e32.push (← `(⟨$lit, $(mkIdent (base ++ `host32))⟩))
        e64 := e64.push (← `(⟨$lit, $(mkIdent (base ++ `host64))⟩))
      | some false => skipped := skipped.push (← `(($(Syntax.mkNumLit (toString seed)), "refused")))
      | none => skipped := skipped.push (← `(($(Syntax.mkNumLit (toString seed)), "analysis did not come back in 3 s")))
    let f64 := mkIdent (tbl.getId ++ `f64)
    let sk := mkIdent (tbl.getId ++ `skipped)
    elabCommand (← `(def $tbl : List ((s : Nat) × Host.Code (Gen.gKernel (UInt64.ofNat s)).toKernel Float32) := [$e32,*]))
    elabCommand (← `(def $f64 : List ((s : Nat) × Host.Code (Gen.gKernel (UInt64.ofNat s)).toKernel Float) := [$e64,*]))
    elabCommand (← `(def $sk : List (Nat × String) := [$skipped,*]))
  | _ => throwUnsupportedSyntax

end NumLeanNativeFalse.FuzzCmd
