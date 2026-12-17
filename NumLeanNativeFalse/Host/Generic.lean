import NumLeanNativeFalse.Host.Jit

/-!
# Code generic in the scalar

`Tensor.ofFnK`, `Tensor.map`, `Tensor.zipWith` in a function generic over `RealModelOps R Rs` launch through the `KernelOps` of
the model. A program that uses them at `Float32` or `Float64` runs the kernels that the JIT compiles for them. Here each
such function is compared with the same expression written with the operations of the scalar.
-/

namespace NumLeanNativeFalse.Generic

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse.Printed NumLeanNativeFalse.Powers

section
variable {R Rs : Type} [RealModelOps R Rs]

def powers {n : Nat} (x : R^[n]) : R^[n] := Tensor.ofFnK fun i => x[i] ^ 5 + x[i] ^ 2 * x[i] - x[i] / 3.0
def functions {n : Nat} (x : R^[n]) : R^[n] :=
  Tensor.ofFnK fun i => ROps.sin x[i] + ROps.exp x[i] * ROps.tanh x[i] + ROps.sqrt (ROps.abs x[i])
def captured {n : Nat} (a : R) (x y : R^[n]) : R^[n] := Tensor.ofFnK fun i => a * x[i] + y[i] * a
def grid {m n : Nat} (A : R^[m, n]) (x : R^[n]) : R^[m, n] := Tensor.ofFnK fun (i, j) => A[i, j] - x[j] * A[i, j]
def mapped {n : Nat} (x : R^[n]) : R^[n] := x.map fun v => v ^ 7 + ROps.sin v / 3.0
def zipped {n : Nat} (x y : R^[n]) : R^[n] := x.zipWith (fun a b => a * b + ROps.cos a) y

end

/-- The functions at the two scalars, not inlined: compiled for the scalar, as in a program. -/
@[noinline] def powers32 {n : Nat} (x : Float32^[n]) : Float32^[n] := powers x
@[noinline] def powers64 {n : Nat} (x : Float^[n]) : Float^[n] := powers x
@[noinline] def functions32 {n : Nat} (x : Float32^[n]) : Float32^[n] := functions x
@[noinline] def functions64 {n : Nat} (x : Float^[n]) : Float^[n] := functions x
@[noinline] def captured32 {n : Nat} (a : Float32) (x y : Float32^[n]) : Float32^[n] := captured a x y
@[noinline] def captured64 {n : Nat} (a : Float) (x y : Float^[n]) : Float^[n] := captured a x y
@[noinline] def grid32 {m n : Nat} (A : Float32^[m, n]) (x : Float32^[n]) : Float32^[m, n] := grid A x
@[noinline] def grid64 {m n : Nat} (A : Float^[m, n]) (x : Float^[n]) : Float^[m, n] := grid A x
@[noinline] def mapped32 {n : Nat} (x : Float32^[n]) : Float32^[n] := mapped x
@[noinline] def mapped64 {n : Nat} (x : Float^[n]) : Float^[n] := mapped x
@[noinline] def zipped32 {n : Nat} (x y : Float32^[n]) : Float32^[n] := zipped x y
@[noinline] def zipped64 {n : Nat} (x y : Float^[n]) : Float^[n] := zipped x y

/-- Every function at `n` entries, against the expression on the arrays. -/
def sized (n : Nat) (a32 : Float32) (a64 : Float) : List (String × Outcome) :=
  let x := bases32 n; let y := floats32 n 5
  let u := bases64 n; let v := floats64 n 5
  let xs := arr x; let ys := arr y; let us := arr u; let vs := arr v
  let m := 3
  let A : Float32^[m, n] := Tensor.ofFn fun (i, j) => xs[(j.val + i.val) % n]!
  let B : Float^[m, n] := Tensor.ofFn fun (i, j) => us[(j.val + i.val) % n]!
  let ix := (Array.range m).flatMap fun i => (Array.range n).map fun j => (i, j)
  [(s!"powers, Float32, {n}", compare32 (xs.map fun x => x ^ 5 + x ^ 2 * x - x / 3.0) (arr (powers32 x))),
   (s!"powers, Float64, {n}", compare64 (us.map fun x => x ^ 5 + x ^ 2 * x - x / 3.0) (arr (powers64 u))),
   (s!"functions, Float32, {n}", compare32 (xs.map fun x => x.sin + x.exp * x.tanh + x.abs.sqrt) (arr (functions32 x))),
   (s!"functions, Float64, {n}", compare64 (us.map fun x => x.sin + x.exp * x.tanh + x.abs.sqrt) (arr (functions64 u))),
   (s!"a captured scalar, Float32, {n}", compare32 (Array.zipWith (fun x y => a32 * x + y * a32) xs ys) (arr (captured32 a32 x y))),
   (s!"a captured scalar, Float64, {n}", compare64 (Array.zipWith (fun x y => a64 * x + y * a64) us vs) (arr (captured64 a64 u v))),
   (s!"two axes, Float32, {n}", compare32 (ix.map fun (i, j) => let e := xs[(j + i) % n]!; e - ys[j]! * e) (grid32 A y).data.toArray),
   (s!"two axes, Float64, {n}", compare64 (ix.map fun (i, j) => let e := us[(j + i) % n]!; e - vs[j]! * e) (grid64 B v).data.toArray),
   (s!"map, Float32, {n}", compare32 (xs.map fun v => v ^ 7 + v.sin / 3.0) (arr (mapped32 x))),
   (s!"map, Float64, {n}", compare64 (us.map fun v => v ^ 7 + v.sin / 3.0) (arr (mapped64 u))),
   (s!"zipWith, Float32, {n}", compare32 (Array.zipWith (fun a b => a * b + a.cos) xs ys) (arr (zipped32 x y))),
   (s!"zipWith, Float64, {n}", compare64 (Array.zipWith (fun a b => a * b + a.cos) us vs) (arr (zipped64 u v)))]

def inner (_ : Unit) : IO Outcome := do
  let a32 ← hide (0.7 : Float32)
  let a64 ← hide (-1.3 : Float)
  let os ← hide ([0, 1, 7, 20000].flatMap fun n => sized n a32 a64)
  match cases os with
  | .holds d =>
    let kernels := (← Host.Jit.count 0) + (← Host.Jit.count 1)
    -- asked after the count: it compiles a kernel of its own
    return .holds s!"{d}; {kernels} kernels of the JIT{if jitWorks () then "" else " (no JIT)"}"
  | o => return o

/-- With the JIT, which must have served the kernels, and without it. The process of the first has the default settings, whatever this one
has, so it says itself whether its JIT works. -/
def generic (_ : Unit) : IO Outcome := do
  let on := (← JitTests.inner "jit/inner/generic" #[]).getD (.error "the program stopped")
  let off := (← JitTests.inner "jit/inner/generic" #[("NUMLEAN_JIT", some "off")]).getD (.error "the program stopped")
  return match needsJit on, JitTests.expect "; 0 kernels of the JIT" off with
  | .holds d, .holds _ => JitTests.expect "; 12 kernels of the JIT" (.holds s!"{d}; the same with NUMLEAN_JIT=off")
  | .holds _, o => o
  | o, _ => o

def hidden : List Test := [JitTests.mk here% "inner/generic" .exactCore Gaps.jit (target% Host.Jit.launchNewWith) none "The generic functions in this process." inner]

def tests : List Test := [
  -- it calls sin, cos, exp, tanh, pow, as the tests printed/sin, …
  JitTests.mk here% "generic" .unspecified Gaps.jit (target% Host.Jit.launchNewWith) none
    "Functions generic over RealModelOps (ofFnK with powers, elementary functions, a captured scalar and two axes, map, zipWith) used at \
    Float32 and Float64 on 0, 1, 7 and 20000 entries of every kind: the launches of the JIT, against the same expressions on \
    the scalars, with the JIT (twelve kernels, counted) and with NUMLEAN_JIT=off." generic]

end NumLeanNativeFalse.Generic
