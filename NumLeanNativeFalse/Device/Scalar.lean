import NumLeanNativeFalse.Device.Printed
import NumLeanNativeFalse.Host.Tuning

/-!
# The device scalar `CLFloat32` against the host's

* **Logical body**: the operation of the host `Float32` (`CLFloat32` is logically the host scalar), also for the
  elementary functions (`exp`, `log`, `sin`, …).
* **Run-time body**: on scalars that are on the device, one device kernel; an elementary function reads its operand
  back and runs on the host, or, with `NUMLEAN_OPENCL_SCALAR_FN=device`, is one device kernel whose last bit is the
  device's (an opt-in that NumLeanOpenCL documents as unsound).
* **Theorems a difference refutes**: `CLFloat32.toHost_add`, `CLFloat32.toHost_exp`, …: reading back commutes with
  the operation.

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

/-- The elementary functions: of the device scalar, of the host, and the theorem that relates them. -/
def fns : List (String × (CLFloat32 → CLFloat32) × (Float32 → Float32) × Lean.Name) :=
  [("exp", CLFloat32.exp, Float32.exp, ``CLFloat32.toHost_exp), ("log", CLFloat32.log, Float32.log, ``CLFloat32.toHost_log),
   ("sin", CLFloat32.sin, Float32.sin, ``CLFloat32.toHost_sin), ("cos", CLFloat32.cos, Float32.cos, ``CLFloat32.toHost_cos),
   ("tan", CLFloat32.tan, Float32.tan, ``CLFloat32.toHost_tan), ("sinh", CLFloat32.sinh, Float32.sinh, ``CLFloat32.toHost_sinh),
   ("cosh", CLFloat32.cosh, Float32.cosh, ``CLFloat32.toHost_cosh), ("tanh", CLFloat32.tanh, Float32.tanh, ``CLFloat32.toHost_tanh),
   ("asin", CLFloat32.asin, Float32.asin, ``CLFloat32.toHost_asin), ("acos", CLFloat32.acos, Float32.acos, ``CLFloat32.toHost_acos),
   ("atan", CLFloat32.atan, Float32.atan, ``CLFloat32.toHost_atan)]

/-- A function of a pending operand and of a host operand, read back, against the host's function. -/
def fnCases (f : CLFloat32 → CLFloat32) (g : Float32 → Float32) : IO Outcome := do
  let (x, xa) := operands 1
  let want := xa.map g
  let pending := Array.ofFn fun (i : Fin count) => (OpenCLType.toHost (f x[i]) : Float32)
  let fromHost := Array.ofFn fun (i : Fin count) => (OpenCLType.toHost (f (OpenCLType.toDevice xa[i]!)) : Float32)
  return cases [("a pending operand", compare32 want pending s!"{count} operands"),
    ("a host operand", compare32 want fromHost s!"{count} operands")]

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
    { mk here% "div" .claimed (target% NumLean.CLFloat32.div) (theorem% NumLean.CLFloat32.toHost_div)
      "Computes div on numbers that live on the GPU and reads the result back, against the same operation on the CPU. NumLean's theorems treat the two as identical. OpenCL allows a device an error of 2.5 units in the last place here; one that rounds correctly says so."
      fun _ => binary (fun a b => a / b) (fun a b => a / b)
      with certified := some "Certified.DeviceDivision" },
    mk here% "neg" .exactCore (target% NumLean.CLFloat32.neg) (theorem% NumLean.CLFloat32.toHost_neg)
      "Computes neg on numbers that live on the GPU and reads the result back, against the same operation on the CPU. NumLean's theorems treat the two as identical, and for this operation the standards agree."
      fun _ => unary (fun a => -a) (fun a => -a),
    mk here% "abs" .exactCore (target% NumLean.CLFloat32.abs) (theorem% NumLean.CLFloat32.toHost_abs)
      "Computes abs on numbers that live on the GPU and reads the result back, against the same operation on the CPU. NumLean's theorems treat the two as identical, and for this operation the standards agree."
      fun _ => unary (CLFloat32.abs) (Float32.abs),
    mk here% "sqrt" .claimed (target% NumLean.CLFloat32.sqrt) (theorem% NumLean.CLFloat32.toHost_sqrt)
      "Computes sqrt on numbers that live on the GPU and reads the result back, against the same operation on the CPU. NumLean's theorems treat the two as identical. OpenCL allows a device an error of 3 units in the last place here; one that rounds correctly says so."
      fun _ => unary (CLFloat32.sqrt) (Float32.sqrt),
    ] ++
  fns.map (fun (name, f, g, thm) =>
    { name := s!"CLFloat32/{name}", loc := here%, target := target% NumLean.CLFloat32.exp, breaks := some thm,
      layer := .plumbing, gap := Gaps.deviceFn,
      doc := s!"{name} of device scalars is logically the host's Float32.{name}, and runs on the host: of an element of \
        a device tensor and of the same value as a host operand, read back, against Float32.{name} on {count} operands \
        of every kind.",
      run := fun _ => fnCases f g }) ++
  [{ name := "CLFloat32/device-mode", loc := here%, target := target% NumLean.CLFloat32.exp,
     breaks := some ``CLFloat32.toHost_exp, layer := .plumbing, gap := Gaps.deviceFn,
     assumes := some Gaps.deviceMode,
     doc := "The same functions in a process with NUMLEAN_OPENCL_SCALAR_FN=device: they run on the device, with the \
       device's last bit, while the theorems still say Float32.exp, … of the host.",
     run := fun _ => Tuning.inChild "device/inner/scalar-fns" #[("NUMLEAN_OPENCL_SCALAR_FN", some "device")] },
   { name := "CLFloat32/device-mode-one-function", loc := here%, target := target% NumLean.CLFloat32.exp,
     breaks := none, layer := .plumbing, gap := Gaps.deviceFn, assumes := some Gaps.deviceMode,
     doc := "With NUMLEAN_OPENCL_SCALAR_FN=device a function must not depend on where its operand lives: an element of \
       a device tensor (pending) and the same value as a host operand give the same bits.",
     run := fun _ => Tuning.inChild "device/inner/scalar-fns-consistent" #[("NUMLEAN_OPENCL_SCALAR_FN", some "device")] }]

def hidden : List Test := [
  { name := "device/inner/scalar-fns", loc := here%, target := target% NumLean.CLFloat32.exp, breaks := none,
    layer := .plumbing, gap := Gaps.deviceFn, doc := "Every elementary function of CLFloat32 against the host's, in \
      this process.", run := fun _ => do
      let mut os := []
      for (name, f, g, _) in fns do os := os ++ [(name, ← fnCases f g)]
      return cases os },
  { name := "device/inner/scalar-fns-consistent", loc := here%, target := target% NumLean.CLFloat32.exp,
    breaks := none, layer := .plumbing, gap := Gaps.deviceFn, doc := "Every elementary function of CLFloat32 of a \
      pending operand against the same of a host operand, in this process.", run := fun _ => do
      let (x, xa) := operands 1
      return cases (fns.map fun (name, f, _, _) =>
        let pending := Array.ofFn fun (i : Fin count) => (OpenCLType.toHost (f x[i]) : Float32)
        let fromHost := Array.ofFn fun (i : Fin count) => (OpenCLType.toHost (f (OpenCLType.toDevice xa[i]!)) : Float32)
        (name, compare32 fromHost pending s!"{count} operands")) }]

end NumLeanNativeFalse.DeviceScalar
