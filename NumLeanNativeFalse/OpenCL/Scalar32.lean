import NumLeanNativeFalse.Kernel.RunCL32

/-!
# Entry points: the operations of the device scalar `CLFloat32` (NumLeanOpenCL)

* **Logical body**: the operation of the host `Float32` on the model (`CLFloat32` is a structure around it).
* **Run-time body** (`addImpl`, `expImpl`, …): on scalars that are on the device, one device kernel.
* **Theorems a difference refutes**: `CLFloat32.toHost_add`, `toHost_exp`, …: reading back commutes with the
  operation. Each holds by unfolding the logical body.

The operands are elements of a device tensor, so that they are on the device (an operation on two host-side
scalars is computed on the host, where the theorem is trivially what runs).
-/

namespace NumLeanNativeFalse.Scalar32

open KernelLang NumLean

def mk (loc name : String) (layer : Layer) (target : Target) (breaks : Lean.Name) (doc : String) (run : IO Outcome) : Test :=
  { name := s!"CLFloat32/{name}", target, breaks := some breaks, layer, gap := Gaps.deviceScalar, doc, run, loc }

def count : Nat := 2048

def operands (salt : Nat) : (CL Float32)^[count] × Array Float32 :=
  let a := RunCL32.floats count salt
  (dev32 (Tensor.ofFn fun i => a[i]!), a)

def unary (dev : CLFloat32 → CLFloat32) (host : Float32 → Float32) : IO Outcome := do
  let (x, xa) := operands 1
  let d := (Array.ofFn fun (i : Fin count) => (OpenCLType.toHost (dev x[i]) : Float32))
  return compare32 (xa.map host) d s!"{count} operands"

def binary (dev : CLFloat32 → CLFloat32 → CLFloat32) (host : Float32 → Float32 → Float32) : IO Outcome := do
  let (x, xa) := operands 1
  let (y, ya) := operands 2
  let d := (Array.ofFn fun (i : Fin count) => (OpenCLType.toHost (dev x[i] y[i]) : Float32))
  return compare32 (Array.zipWith host xa ya) d s!"{count} pairs of operands"

def tests : List Test :=
  [
    mk here% "add" .exactCore (target% NumLean.CLFloat32.add) (theorem% NumLean.CLFloat32.toHost_add)
      "`a + b` on device scalars, read back, against `+` of the host on the same operands."
      (binary (fun a b => a + b) (fun a b => a + b)),
    mk here% "sub" .exactCore (target% NumLean.CLFloat32.sub) (theorem% NumLean.CLFloat32.toHost_sub)
      "`a - b` on device scalars, read back, against `-` of the host on the same operands."
      (binary (fun a b => a - b) (fun a b => a - b)),
    mk here% "mul" .exactCore (target% NumLean.CLFloat32.mul) (theorem% NumLean.CLFloat32.toHost_mul)
      "`a * b` on device scalars, read back, against `*` of the host on the same operands."
      (binary (fun a b => a * b) (fun a b => a * b)),
    mk here% "div" .claimed (target% NumLean.CLFloat32.div) (theorem% NumLean.CLFloat32.toHost_div)
      "`a / b` on device scalars, read back, against `/` of the host on the same operands."
      (binary (fun a b => a / b) (fun a b => a / b)),
    mk here% "neg" .exactCore (target% NumLean.CLFloat32.neg) (theorem% NumLean.CLFloat32.toHost_neg)
      "`neg` of a device scalar, read back, against `neg` of the host."
      (unary (fun a => -a) (fun a => -a)),
    mk here% "abs" .exactCore (target% NumLean.CLFloat32.abs) (theorem% NumLean.CLFloat32.toHost_abs)
      "`abs` of a device scalar, read back, against `abs` of the host."
      (unary (CLFloat32.abs) (Float32.abs)),
    mk here% "sqrt" .claimed (target% NumLean.CLFloat32.sqrt) (theorem% NumLean.CLFloat32.toHost_sqrt)
      "`sqrt` of a device scalar, read back, against `sqrt` of the host."
      (unary (CLFloat32.sqrt) (Float32.sqrt)),
    mk here% "exp" .unspecified (target% NumLean.CLFloat32.exp) (theorem% NumLean.CLFloat32.toHost_exp)
      "`exp` of a device scalar, read back, against `exp` of the host (the C library's)."
      (unary (CLFloat32.exp) (Float32.exp)),
    mk here% "log" .unspecified (target% NumLean.CLFloat32.log) (theorem% NumLean.CLFloat32.toHost_log)
      "`log` of a device scalar, read back, against `log` of the host (the C library's)."
      (unary (CLFloat32.log) (Float32.log)),
    mk here% "sin" .unspecified (target% NumLean.CLFloat32.sin) (theorem% NumLean.CLFloat32.toHost_sin)
      "`sin` of a device scalar, read back, against `sin` of the host (the C library's)."
      (unary (CLFloat32.sin) (Float32.sin)),
    mk here% "cos" .unspecified (target% NumLean.CLFloat32.cos) (theorem% NumLean.CLFloat32.toHost_cos)
      "`cos` of a device scalar, read back, against `cos` of the host (the C library's)."
      (unary (CLFloat32.cos) (Float32.cos)),
    mk here% "tan" .unspecified (target% NumLean.CLFloat32.tan) (theorem% NumLean.CLFloat32.toHost_tan)
      "`tan` of a device scalar, read back, against `tan` of the host (the C library's)."
      (unary (CLFloat32.tan) (Float32.tan)),
    mk here% "sinh" .unspecified (target% NumLean.CLFloat32.sinh) (theorem% NumLean.CLFloat32.toHost_sinh)
      "`sinh` of a device scalar, read back, against `sinh` of the host (the C library's)."
      (unary (CLFloat32.sinh) (Float32.sinh)),
    mk here% "cosh" .unspecified (target% NumLean.CLFloat32.cosh) (theorem% NumLean.CLFloat32.toHost_cosh)
      "`cosh` of a device scalar, read back, against `cosh` of the host (the C library's)."
      (unary (CLFloat32.cosh) (Float32.cosh)),
    mk here% "tanh" .unspecified (target% NumLean.CLFloat32.tanh) (theorem% NumLean.CLFloat32.toHost_tanh)
      "`tanh` of a device scalar, read back, against `tanh` of the host (the C library's)."
      (unary (CLFloat32.tanh) (Float32.tanh)),
    mk here% "asin" .unspecified (target% NumLean.CLFloat32.asin) (theorem% NumLean.CLFloat32.toHost_asin)
      "`asin` of a device scalar, read back, against `asin` of the host (the C library's)."
      (unary (CLFloat32.asin) (Float32.asin)),
    mk here% "acos" .unspecified (target% NumLean.CLFloat32.acos) (theorem% NumLean.CLFloat32.toHost_acos)
      "`acos` of a device scalar, read back, against `acos` of the host (the C library's)."
      (unary (CLFloat32.acos) (Float32.acos)),
    mk here% "atan" .unspecified (target% NumLean.CLFloat32.atan) (theorem% NumLean.CLFloat32.toHost_atan)
      "`atan` of a device scalar, read back, against `atan` of the host (the C library's)."
      (unary (CLFloat32.atan) (Float32.atan)) ]

end NumLeanNativeFalse.Scalar32
