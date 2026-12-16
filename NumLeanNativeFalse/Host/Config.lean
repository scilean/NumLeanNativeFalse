import NumLeanNativeFalse.Host.Printed

/-!
# How the C of a kernel is compiled

The JIT compiles the text of a kernel for the widest vectors of the CPU (gap `wide-build`); `NUMLEAN_JIT_TARGET=default` leaves
the target of the compiler. The builds that a module registers are tested by the program `nativefalse-registered`
(`Registered/`), the flags of a package (gap `compile-flags`) in `Misconfigured/`.
-/

namespace NumLeanNativeFalse.Config

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse.Printed

def mk (loc name : String) (layer : Layer) (gap : Gap) (doc : String) (run : Unit → IO Outcome)
    (assumes : Option String := none) : Test :=
  { name := s!"config/{name}", target := target% KernelLang.Host.Jit.launchWith,
    breaks := some (theorem% KernelLang.Kernel.Lemmas.run_eq), layer, gap, doc, run, loc, assumes }

/-- A sum along a loop, which a C compiler vectorises only when it may reassociate. -/
def sumLoopWide : ElemKernel .real := kernel% (m : int) [x, y] =>
  let mut acc : real := 0
  for k in [0:m] do
    acc := acc + x[k] * y[k]
  return acc

/-- An update of one element per work item. -/
def axpyWide : ElemKernel .real := kernel% (a : real) [x, y] =>
  return a * x[gid] + y[gid] * x[gid] - sqrt(abs(y[gid]))

/-- Integers and reals in one loop: a remainder, a branch and a conversion, where the compiler makes vectors of integers. -/
def mixWide : ElemKernel .real := kernel% (m : int) [x, t : int] =>
  return real(t[gid] % 7) * x[gid] + select(t[gid] < m, x[gid], 0.5)

def sumCases (_ : Unit) : List (String × Outcome) :=
  let n : Nat := 1000
  [("Float32", launch p32 sumLoopWide ((Int.ofNat n), ()) (AnyBuf.ofTensor (floats32 n 3), AnyBuf.ofTensor (marks p32 n), ()) [4] (vec 4 fun _ => 0)),
   ("Float64", launch p64 sumLoopWide ((Int.ofNat n), ()) (AnyBuf.ofTensor (floats64 n 3), AnyBuf.ofTensor (marks p64 n), ()) [4] (vec 4 fun _ => 0))]

def elementCases (_ : Unit) : List (String × Outcome) := Id.run do
  let mut os : List (String × Outcome) := []
  -- every remainder of a vector of 16, 8 or 4 elements
  for n in [1, 7, 8, 15, 17, 4099] do
    let t : Tensor Int32 (Fin n) := Tensor.ofFn fun i => Int32.ofInt (((i.val * 7919) % 4001 : Nat) - 2000 : Int)
    os := os ++ [
      (s!"axpy, Float32, {n}", launch p32 axpyWide ((0.7 : Float32), ()) (AnyBuf.ofTensor (floats32 n 1), AnyBuf.ofTensor (floats32 n 2), ()) [n] (vec n fun _ => 0)),
      (s!"axpy, Float64, {n}", launch p64 axpyWide ((0.7 : Float), ()) (AnyBuf.ofTensor (floats64 n 1), AnyBuf.ofTensor (floats64 n 2), ()) [n] (vec n fun _ => 0)),
      (s!"integers, Float32, {n}", launch p32 mixWide ((3 : Int), ()) (AnyBuf.ofTensor (floats32 n 1), AnyBuf.ofInt32 t, ()) [n] (vec n fun _ => 0)),
      (s!"integers, Float64, {n}", launch p64 mixWide ((3 : Int), ()) (AnyBuf.ofTensor (floats64 n 1), AnyBuf.ofInt32 t, ()) [n] (vec n fun _ => 0))]
  return os

/-- The outcome with the target for which this process compiles. -/
def withTarget (os : List (String × Outcome)) : IO Outcome := do
  let t ← Host.Jit.theTarget
  return match cases os with
    | .holds d => .holds s!"{d}, target \"{if t.isEmpty then "default" else t}\""
    | o => o

def tests : List Test := [
  mk here% "wide/sum-loop" .exactCore Gaps.wideBuild
    "A dot product along a loop, compiled for the widest vectors of the CPU, against the semantics." fun _ => do
    withTarget (sumCases ()),
  mk here% "wide/elementwise" .claimed Gaps.wideBuild
    "a x + y x - sqrt |y| on floats of every kind, and a kernel of remainders, branches and conversions of integers, at 1 to 4099 \
    work items (every remainder of a vector), compiled for the widest vectors of the CPU, against the semantics." fun _ => do
    withTarget (elementCases ())]

end NumLeanNativeFalse.Config
