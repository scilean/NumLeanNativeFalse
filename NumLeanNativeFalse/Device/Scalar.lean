import NumLeanNativeFalse.Device.Printed

/-!
# The device scalar `CLFloat32` against the host's

* **Logical body**: for `+ - * /`, `sqrt`, `abs`, negation the operation of the host `Float32` (`CLFloat32` is
  logically the host scalar); since NumLeanOpenCL `4996648`, for the elementary functions (`exp`, `log`, `sin`, …)
  the device's own function `devFn f`, opaque, with no law.
* **Run-time body**: on scalars that are on the device, one device kernel; on host operands of an elementary
  function, one device kernel too (`devApply`).
* **Theorems a difference refutes**: `CLFloat32.toHost_add`, …: reading back commutes with the operation; and
  `CLFloat32.toHost_exp`, …: reading back is `devFn f`, one function.

The operands are elements of a device tensor, so that they are on the device.
-/

namespace NumLeanNativeFalse.DeviceScalar

open NumLean NumLean.KernelLang NumLean.Tensor

def mk (loc name : String) (layer : Layer) (target : Target) (breaks : Lean.Name) (doc : String)
    (run : Unit → IO Outcome) : Test :=
  { name := s!"CLFloat32/{name}", target, breaks := some breaks, layer, gap := Gaps.deviceScalar, doc, run, loc,
    certified := none }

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
    ] ++
  [("exp", CLFloat32.exp, CLFn.exp, ``CLFloat32.toHost_exp), ("log", CLFloat32.log, .log, ``CLFloat32.toHost_log),
   ("sin", CLFloat32.sin, .sin, ``CLFloat32.toHost_sin), ("cos", CLFloat32.cos, .cos, ``CLFloat32.toHost_cos),
   ("tan", CLFloat32.tan, .tan, ``CLFloat32.toHost_tan), ("sinh", CLFloat32.sinh, .sinh, ``CLFloat32.toHost_sinh),
   ("cosh", CLFloat32.cosh, .cosh, ``CLFloat32.toHost_cosh), ("tanh", CLFloat32.tanh, .tanh, ``CLFloat32.toHost_tanh),
   ("asin", CLFloat32.asin, .asin, ``CLFloat32.toHost_asin), ("acos", CLFloat32.acos, .acos, ``CLFloat32.toHost_acos),
   ("atan", CLFloat32.atan, .atan, ``CLFloat32.toHost_atan)].map fun (name, f, fn, thm) =>
    { name := s!"CLFloat32/{name}", loc := here%, target := target% NumLean.CLFloat32.devFn, breaks := some thm,
      layer := .plumbing, gap := Gaps.deviceFn,
      doc := s!"{name} of device scalars is logically devFn .{name}, the device's function, with no law. It must be one \
        function: {name} of an operand on the device (a pending result), of the same value as a host operand, and \
        devFn .{name} itself, read back, give the same bits on {count} operands of every kind.",
      run := fun _ => do
        let (x, xa) := operands 1
        let pending := Array.ofFn fun (i : Fin count) => (OpenCLType.toHost (f (x[i] + 0)) : Float32)
        let fromHost := Array.ofFn fun (i : Fin count) => (OpenCLType.toHost (f (OpenCLType.toDevice xa[i]!)) : Float32)
        let direct := xa.map (CLFloat32.devFn fn)
        return cases [("pending against host operand", compare32 fromHost pending s!"{count} operands"),
          ("devFn against host operand", compare32 fromHost direct s!"{count} operands")] }

end NumLeanNativeFalse.DeviceScalar
