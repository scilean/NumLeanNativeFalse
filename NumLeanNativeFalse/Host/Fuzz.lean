import NumLeanNativeFalse.Host.FuzzA
import NumLeanNativeFalse.Host.FuzzB
import NumLeanNativeFalse.Host.FuzzC

/-!
# Random kernels against the semantics

Every compiled random kernel of the tables, launched at `Float32` over 41 work items with twelve pairs of `int`
parameters at the edges of the machine integers (`Gen.paramSets`), a buffer of integers that holds both ends of
the 32-bit range (`Gen.tbuf`), and two buffers of reals. Every compiled code valid for a launch against the
semantics (`launch`).
-/

namespace NumLeanNativeFalse.Fuzz

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse.Gen

/-- One kernel over the parameter sets. -/
def runOne (s : Nat) (c : Host.Code (Gen.gKernel (UInt64.ofNat s)).toKernel Float32) : Nat × Nat × Option String :=
  Id.run do
    let n := 41
    let x : Tensor Float32 (Fin 29) := marks p32 29 1
    let y : Tensor Float32 (Fin 53) := marks p32 53 1000
    let t := tbuf 37 s
    let mut ran := 0
    let mut slow := 0
    for (p, q) in paramSets, flag in [true, false, true, false, false, true, true, false, true, false, true, false] do
      let params : Env Float32 (Gen.gKernel (UInt64.ofNat s)).toKernel.sig.params := (p, (q, (flag, ())))
      let ins : Ins Float32 (Gen.gKernel (UInt64.ofNat s)).toKernel.sig.bufs :=
        (AnyBuf.ofTensor x, (AnyBuf.ofInt32 t, (AnyBuf.ofTensor y, ())))
      match verdict c params ins [n] 0 n with
      | .semantics => slow := slow + 1
      | _ =>
        ran := ran + 1
        if let .refuted w := launch p32 c params ins [n] (vec n fun _ => 0) then
          return (ran, slow, some s!"random kernel {s} with p = {p}, q = {q}, flag = {flag}: {w}")
    return (ran, slow, none)

def runTable (name : String) (tbl : List ((s : Nat) × Host.Code (Gen.gKernel (UInt64.ofNat s)).toKernel Float32))
    (skipped : List (Nat × String)) : IO Outcome := do
  let mut ran := 0
  let mut slow := 0
  for ⟨s, c⟩ in tbl do
    let (r, sl, bad) := runOne s c
    ran := ran + r
    slow := slow + sl
    if let some w := bad then return .refuted w
  let refused := (skipped.filter (·.2 == "refused")).map (·.1)
  let hung := (skipped.filter (·.2 != "refused")).map (·.1)
  if !hung.isEmpty then
    return .refuted s!"{name}: the analysis of the kernels of the seeds {hung} did not come back in 3 s when this package was built (they are not compiled; a module that tagged one would not build). {tbl.length} kernels compiled, {ran} launches compared, all equal to the semantics"
  return .holds s!"{name}: {tbl.length} kernels, {ran} launches compared, {slow} ran the semantics; refused by the attribute (no bound of their integers): {refused}"

def tests : List Test := [
  { name := "fuzz/seeds-1-50", loc := here%, target := target% KernelLang.Host.Compiled.trustedCall,
    breaks := some (theorem% KernelLang.Host.Compiled.Lemmas.runAt_eq), layer := .plumbing, gap := Gaps.printedC,
    doc := "Fifty random float-free kernels (integer arithmetic, branches, loops, loads through a buffer of \
      integers), compiled when this package is built, each launched over twelve pairs of parameters at the edges \
      of the machine integers against the semantics: a fuzzer of the code generator and of the integer analysis.",
    run := fun _ => runTable "seeds 1 to 50" tableA tableA.skipped },
  { name := "fuzz/seeds-51-150", loc := here%, target := target% KernelLang.Host.Compiled.trustedCall,
    breaks := some (theorem% KernelLang.Host.Compiled.Lemmas.runAt_eq), layer := .plumbing, gap := Gaps.printedC,
    doc := "A hundred more random float-free kernels, seeds 51 to 150, as fuzz/seeds-1-50.",
    run := fun _ => runTable "seeds 51 to 150" tableB tableB.skipped },
  { name := "fuzz/seeds-151-250", loc := here%, target := target% KernelLang.Host.Compiled.trustedCall,
    breaks := some (theorem% KernelLang.Host.Compiled.Lemmas.runAt_eq), layer := .plumbing, gap := Gaps.printedC,
    doc := "A hundred more random float-free kernels, seeds 151 to 250, as fuzz/seeds-1-50.",
    run := fun _ => runTable "seeds 151 to 250" tableC tableC.skipped }]

end NumLeanNativeFalse.Fuzz
