import NumLeanNativeFalse.FuzzCmd

/-!
# Random kernels against the semantics

Random kernels by seed (`FuzzCmd.lean`), compiled by the JIT and launched at `Float32` over 41 work items with twelve pairs of
`int` parameters at the edges of the machine integers (`Gen.paramSets`), a buffer of integers that holds both ends of the 32-bit
range (`Gen.tbuf`), and two buffers of reals; into an output with contents and into a fresh one, whose memory was left with other
numbers (`launch`). The kernels are float-free (`Gen.lean`): integers, branches, loops, loads, `real(i % 4096)`.
-/

namespace NumLeanNativeFalse.Fuzz

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse.Gen NumLeanNativeFalse.FuzzCmd

/-- One kernel over the parameter sets: the launches that ran C, those that ran the semantics, and what differs. -/
def runOne (s : Nat) : Nat × Nat × Option Outcome := Id.run do
  let k := kernelOf s
  let n := 41
  let x : Tensor Float32 (Fin 29) := marks p32 29 1
  let y : Tensor Float32 (Fin 53) := marks p32 53 1000
  let t := tbuf 37 s
  let mut ran := 0
  let mut slow := 0
  for (p, q) in paramSets, flag in [true, false, true, false, false, true, true, false, true, false, true, false] do
    let params : Env Float32 k.toKernel.sig.params := (p, (q, (flag, ())))
    let ins : Ins Float32 k.toKernel.sig.bufs := (AnyBuf.ofTensor x, (AnyBuf.ofInt32 t, (AnyBuf.ofTensor y, ())))
    let zeros : Tensor Float32 (Fin n) := vec n fun _ => 0
    if ranC k.toKernel params ins [n] zeros then ran := ran + 1 else slow := slow + 1
    match launch p32 k params ins [n] zeros with
    | .holds _ => pure ()
    | o =>
      let say := s!"random kernel {s} with p = {p}, q = {q}, flag = {flag}: {o.detail}"
      return (ran, slow, some (if o matches .refuted _ then .refuted say else .error say))
  return (ran, slow, none)

/-- The kernels of `n` seeds from `s` on. -/
def runSeeds (s n : Nat) : IO Outcome := do
  let (good, skipped) ← seeds s n
  let mut ran := 0
  let mut slow := 0
  for i in good do
    let (r, sl, bad) := runOne i
    ran := ran + r
    slow := slow + sl
    if let some o := bad then return o
  let refused := (skipped.filter (·.2 == "refused")).map (·.1)
  let hung := (skipped.filter (·.2 != "refused")).map (·.1)
  let what := s!"{good.length} kernels, {ran} launches of C compared, {slow} ran the semantics; without a bound of their integers: {refused}"
  if !hung.isEmpty then return .refuted s!"the analysis of the kernels of the seeds {hung} did not come back in 3 s; {what}"
  if ran == 0 then return .skipped s!"no launch ran C; {what}"
  return .holds what

def mk (loc : String) (s n : Nat) (doc : String) : Test :=
  { name := s!"fuzz/seeds-{s}-{s + n - 1}", loc, target := target% KernelLang.Host.Jit.launchWith,
    breaks := some (theorem% KernelLang.Kernel.Lemmas.run_eq), layer := .plumbing, gap := Gaps.printedC, doc,
    run := fun _ => runSeeds s n }

def tests : List Test := [
  mk here% 1 50 "Fifty random float-free kernels (integer arithmetic, branches, loops, loads through a buffer of integers), compiled \
    when the test runs, each launched over twelve pairs of parameters at the edges of the machine integers against the semantics: a \
    fuzzer of the code generator, of the integer analysis and of the test in C.",
  mk here% 51 100 "A hundred more random float-free kernels, seeds 51 to 150, as fuzz/seeds-1-50.",
  mk here% 151 100 "A hundred more random float-free kernels, seeds 151 to 250, as fuzz/seeds-1-50."]

end NumLeanNativeFalse.Fuzz
