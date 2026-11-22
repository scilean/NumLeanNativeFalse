import NumLeanNativeFalse.Device.Printed

/-!
# The device scalar `CLFloat32` against the host's

* **Logical body**: the operation of the host `Float32` (`CLFloat32` is logically the host scalar).
* **Run-time body**: on scalars that are on the device, one device kernel.
* **Theorems a difference refutes**: `CLFloat32.toHost_add`, `toHost_exp`, …: reading back commutes with the
  operation. Each holds by unfolding the logical body.

The operands are elements of a device tensor, so that they are on the device.
-/

namespace NumLeanNativeFalse.DeviceScalar

open NumLean NumLean.KernelLang NumLean.Tensor

def mk (loc name : String) (layer : Layer) (target : Target) (breaks : Lean.Name) (doc : String)
    (run : Unit → IO Outcome) : Test :=
  { name := s!"CLFloat32/{name}", target, breaks := some breaks, layer, gap := Gaps.deviceScalar, doc, run, loc,
    certified := if name == "exp" then some "Certified.DeviceExp" else none }

def count : Nat := 2048

def operands (salt : Nat) : Tensor (CL Float32) (Fin count) × Array Float32 :=
  let a := Printed.floats32 count salt
  (dev32 a, arr a)

def unary (dev : CLFloat32 → CLFloat32) (host : Float32 → Float32) : IO Outcome := do
  let (x, xa) := operands 1
  let d := Array.ofFn fun (i : Fin count) => (OpenCLType.toHost (dev x[i]) : Float32)
  return compare32 (xa.map host) d s!"{count} operands"

def binary (dev : CLFloat32 → CLFloat32 → CLFloat32) (host : Float32 → Float32 → Float32) : IO Outcome := do
  let (x, xa) := operands 1
  let (y, ya) := operands 2
  let d := Array.ofFn fun (i : Fin count) => (OpenCLType.toHost (dev x[i] y[i]) : Float32)
  return compare32 (Array.zipWith host xa ya) d s!"{count} pairs of operands"

def tests : List Test :=
  [
    mk here% "add" .exactCore (target% NumLean.CLFloat32.add) (theorem% NumLean.CLFloat32.toHost_add)
      "Computes add on numbers that live on the GPU and reads the result back, against the same operation on the CPU. NumLean's theorems treat the two as identical, and for this operation the standards agree."
      fun _ => binary (fun a b => a + b) (fun a b => a + b),
    mk here% "sub" .exactCore (target% NumLean.CLFloat32.sub) (theorem% NumLean.CLFloat32.toHost_sub)
      "Computes sub on numbers that live on the GPU and reads the result back, against the same operation on the CPU. NumLean's theorems treat the two as identical, and for this operation the standards agree."
      fun _ => binary (fun a b => a - b) (fun a b => a - b),
    mk here% "mul" .exactCore (target% NumLean.CLFloat32.mul) (theorem% NumLean.CLFloat32.toHost_mul)
      "Computes mul on numbers that live on the GPU and reads the result back, against the same operation on the CPU. NumLean's theorems treat the two as identical, and for this operation the standards agree."
      fun _ => binary (fun a b => a * b) (fun a b => a * b),
    mk here% "div" .claimed (target% NumLean.CLFloat32.div) (theorem% NumLean.CLFloat32.toHost_div)
      "Computes div on numbers that live on the GPU and reads the result back, against the same operation on the CPU. NumLean's theorems treat the two as identical, and for this operation the standards agree."
      fun _ => binary (fun a b => a / b) (fun a b => a / b),
    mk here% "neg" .exactCore (target% NumLean.CLFloat32.neg) (theorem% NumLean.CLFloat32.toHost_neg)
      "Computes neg on numbers that live on the GPU and reads the result back, against the same operation on the CPU. NumLean's theorems treat the two as identical, and for this operation the standards agree."
      fun _ => unary (fun a => -a) (fun a => -a),
    mk here% "abs" .exactCore (target% NumLean.CLFloat32.abs) (theorem% NumLean.CLFloat32.toHost_abs)
      "Computes abs on numbers that live on the GPU and reads the result back, against the same operation on the CPU. NumLean's theorems treat the two as identical, and for this operation the standards agree."
      fun _ => unary (CLFloat32.abs) (Float32.abs),
    mk here% "sqrt" .claimed (target% NumLean.CLFloat32.sqrt) (theorem% NumLean.CLFloat32.toHost_sqrt)
      "Computes sqrt on numbers that live on the GPU and reads the result back, against the same operation on the CPU. NumLean's theorems treat the two as identical, and for this operation the standards agree."
      fun _ => unary (CLFloat32.sqrt) (Float32.sqrt),
    mk here% "exp" .unspecified (target% NumLean.CLFloat32.exp) (theorem% NumLean.CLFloat32.toHost_exp)
      "Computes exp of a number that lives on the GPU and reads the result back, against exp on the CPU (the C library's). NumLean's theorems treat the two as identical; GPUs and C libraries usually differ in the last bit."
      fun _ => unary (CLFloat32.exp) (Float32.exp),
    mk here% "log" .unspecified (target% NumLean.CLFloat32.log) (theorem% NumLean.CLFloat32.toHost_log)
      "Computes log of a number that lives on the GPU and reads the result back, against log on the CPU (the C library's). NumLean's theorems treat the two as identical; GPUs and C libraries usually differ in the last bit."
      fun _ => unary (CLFloat32.log) (Float32.log),
    mk here% "sin" .unspecified (target% NumLean.CLFloat32.sin) (theorem% NumLean.CLFloat32.toHost_sin)
      "Computes sin of a number that lives on the GPU and reads the result back, against sin on the CPU (the C library's). NumLean's theorems treat the two as identical; GPUs and C libraries usually differ in the last bit."
      fun _ => unary (CLFloat32.sin) (Float32.sin),
    mk here% "cos" .unspecified (target% NumLean.CLFloat32.cos) (theorem% NumLean.CLFloat32.toHost_cos)
      "Computes cos of a number that lives on the GPU and reads the result back, against cos on the CPU (the C library's). NumLean's theorems treat the two as identical; GPUs and C libraries usually differ in the last bit."
      fun _ => unary (CLFloat32.cos) (Float32.cos),
    mk here% "tan" .unspecified (target% NumLean.CLFloat32.tan) (theorem% NumLean.CLFloat32.toHost_tan)
      "Computes tan of a number that lives on the GPU and reads the result back, against tan on the CPU (the C library's). NumLean's theorems treat the two as identical; GPUs and C libraries usually differ in the last bit."
      fun _ => unary (CLFloat32.tan) (Float32.tan),
    mk here% "sinh" .unspecified (target% NumLean.CLFloat32.sinh) (theorem% NumLean.CLFloat32.toHost_sinh)
      "Computes sinh of a number that lives on the GPU and reads the result back, against sinh on the CPU (the C library's). NumLean's theorems treat the two as identical; GPUs and C libraries usually differ in the last bit."
      fun _ => unary (CLFloat32.sinh) (Float32.sinh),
    mk here% "cosh" .unspecified (target% NumLean.CLFloat32.cosh) (theorem% NumLean.CLFloat32.toHost_cosh)
      "Computes cosh of a number that lives on the GPU and reads the result back, against cosh on the CPU (the C library's). NumLean's theorems treat the two as identical; GPUs and C libraries usually differ in the last bit."
      fun _ => unary (CLFloat32.cosh) (Float32.cosh),
    mk here% "tanh" .unspecified (target% NumLean.CLFloat32.tanh) (theorem% NumLean.CLFloat32.toHost_tanh)
      "Computes tanh of a number that lives on the GPU and reads the result back, against tanh on the CPU (the C library's). NumLean's theorems treat the two as identical; GPUs and C libraries usually differ in the last bit."
      fun _ => unary (CLFloat32.tanh) (Float32.tanh),
    mk here% "asin" .unspecified (target% NumLean.CLFloat32.asin) (theorem% NumLean.CLFloat32.toHost_asin)
      "Computes asin of a number that lives on the GPU and reads the result back, against asin on the CPU (the C library's). NumLean's theorems treat the two as identical; GPUs and C libraries usually differ in the last bit."
      fun _ => unary (CLFloat32.asin) (Float32.asin),
    mk here% "acos" .unspecified (target% NumLean.CLFloat32.acos) (theorem% NumLean.CLFloat32.toHost_acos)
      "Computes acos of a number that lives on the GPU and reads the result back, against acos on the CPU (the C library's). NumLean's theorems treat the two as identical; GPUs and C libraries usually differ in the last bit."
      fun _ => unary (CLFloat32.acos) (Float32.acos),
    mk here% "atan" .unspecified (target% NumLean.CLFloat32.atan) (theorem% NumLean.CLFloat32.toHost_atan)
      "Computes atan of a number that lives on the GPU and reads the result back, against atan on the CPU (the C library's). NumLean's theorems treat the two as identical; GPUs and C libraries usually differ in the last bit."
      fun _ => unary (CLFloat32.atan) (Float32.atan) ]

end NumLeanNativeFalse.DeviceScalar
