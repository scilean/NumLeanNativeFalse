import NumLeanNativeFalse.Host.Printed

/-!
# How the C of a kernel is compiled

A kernel can be compiled a second time for a CPU with wider vectors, chosen when the program runs (gap
`wide-build`). The flags of the package that tags a kernel (gap `compile-flags`) are tested in `Misconfigured/`.
-/

namespace NumLeanNativeFalse.Config

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse.Printed

def mk (loc name : String) (layer : Layer) (gap : Gap) (doc : String) (run : Unit → IO Outcome)
    (assumes : Option String := none) : Test :=
  { name := s!"config/{name}", target := target% KernelLang.Host.Compiled.trustedCall,
    breaks := some (theorem% KernelLang.Host.Compiled.Lemmas.runAt_eq), layer, gap, doc, run, loc, assumes }

/-- A kernel with a second build for AVX-512: a sum along a loop, which a C compiler vectorises. -/
@[kernel_extern (wide := "avx512f")] def sumLoopWide : ElemKernel .real := kernel% (m : int) [x, y] =>
  let mut acc : real := 0
  for k in [0:m] do
    acc := acc + x[k] * y[k]
  return acc

/-- An update of one element per work item, with a second build for AVX-512. -/
@[kernel_extern (wide := "avx512f")] def axpyWide : ElemKernel .real := kernel% (a : real) [x, y] =>
  return a * x[gid] + y[gid] * x[gid] - sqrt(abs(y[gid]))

/-- The plain and the wide build of a launch called directly, and the semantics: `holds`, or what differs. -/
def wideVsPlain {R Rs : Type} {Rt : {r : Rank} → Shape r → Type} [ROps R] [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] (X : Prec R) {k : Kernel} (c : Host.Code k R)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m)) :
    Outcome :=
  match k, c, params, ins with
  | _, ⟨c, rfl⟩, params, ins =>
    match c.wide with
    | none => .error "the kernel has no wide build"
    | some wd =>
      let call (f : Host.Call c.k R) : Array R :=
        let res := f init.data m 0 c.noAlias 0 params ins gdims 1
        (List.range (ArrayType.size res)).toArray.map fun i => if h : i < ArrayType.size res then ArrayType.get res i h else X.ofFloat 0
      let spec := arr (c.k.evalTensorAt params ins gdims 0 init)
      let plain := (s!"the plain build", compareBy X.bits X.fmt spec (call c.call64) s!"{X.name}, the plain build")
      -- on a CPU without the target the wide text is an illegal instruction, and no launch calls it
      if wd.supported then
        cases [plain, (s!"the wide build", compareBy X.bits X.fmt spec (call wd.call64) s!"{X.name}, the wide build")]
      else match plain.2 with
        | .holds d => .holds s!"{d}; this CPU has no AVX-512: the wide build does not run"
        | o => o

/-- Says in the result when the CPU cannot run the wide build. -/
def noteWide (ran : Bool) : Outcome → Outcome
  | .holds d => .holds (if ran then d else s!"{d}; this CPU has no AVX-512: only the plain build ran")
  | o => o

/-- The CPU has the target of the wide builds. -/
def hasWide : Bool := (sumLoopWide.host32.1.wide.map (·.supported)).getD false

def tests : List Test := [
  mk here% "wide/sum-loop" .exactCore Gaps.wideBuild
    "A dot product along a loop, compiled a second time for AVX-512: the plain and the wide build called \
    directly, each against the semantics (the wide one only runs on a CPU that has AVX-512)." fun _ => do
    let n : Nat := 1000
    return noteWide hasWide <| cases [
      ("Float32", wideVsPlain p32 sumLoopWide.host32 ((Int.ofNat n), ()) (AnyBuf.ofTensor (floats32 n 3), AnyBuf.ofTensor (marks p32 n), ()) [4] (vec 4 fun _ => 0)),
      ("Float64", wideVsPlain p64 sumLoopWide.host64 ((Int.ofNat n), ()) (AnyBuf.ofTensor (floats64 n 3), AnyBuf.ofTensor (marks p64 n), ()) [4] (vec 4 fun _ => 0)),
      ("Float32, the launch", launch p32 sumLoopWide.host32 ((Int.ofNat n), ()) (AnyBuf.ofTensor (floats32 n 3), AnyBuf.ofTensor (marks p32 n), ()) [4] (vec 4 fun _ => 0)),
      ("Float64, the launch", launch p64 sumLoopWide.host64 ((Int.ofNat n), ()) (AnyBuf.ofTensor (floats64 n 3), AnyBuf.ofTensor (marks p64 n), ()) [4] (vec 4 fun _ => 0))],
  mk here% "wide/elementwise" .claimed Gaps.wideBuild
    "a x + y x - sqrt |y| on floats of every kind, compiled a second time for AVX-512: both builds against the \
    semantics, and the launch as a user calls it." fun _ => do
    let n := 4096
    let a32 : Float32 := 0.7
    return noteWide hasWide <| cases [
      ("Float32", wideVsPlain p32 axpyWide.host32 (a32, ()) (AnyBuf.ofTensor (floats32 n 1), AnyBuf.ofTensor (floats32 n 2), ()) [n] (vec n fun _ => 0)),
      ("Float64", wideVsPlain p64 axpyWide.host64 ((0.7 : Float), ()) (AnyBuf.ofTensor (floats64 n 1), AnyBuf.ofTensor (floats64 n 2), ()) [n] (vec n fun _ => 0)),
      ("Float32, the launch", launch p32 axpyWide.host32 (a32, ()) (AnyBuf.ofTensor (floats32 n 1), AnyBuf.ofTensor (floats32 n 2), ()) [n] (vec n fun _ => 0))]]

end NumLeanNativeFalse.Config
