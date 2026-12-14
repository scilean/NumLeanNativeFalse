import NumLeanOpenCL
import NumLeanNativeFalse.Util

/-!
# A launch on an OpenCL device against the semantics

NumLeanOpenCL's instances `KernelOps (CL Float32)` and `KernelOps (CL Float64)` are logically the reference of the
kernel language (`Kernel.evalTensor` at the scalar `CL K`, so `KernelOps.run_eq` holds by `rfl`) and at run time
one launch of the OpenCL that NumLean prints (`Kernel.toOpenCL`). What is trusted is stated once, in
`NumLeanOpenCL/Kernel/Run.lean`.

`onDevice` compares a launch on device tensors with the semantics on host tensors. The theorem under test is about
device tensors (`run = evalTensor` at `CL K`); the host semantics stands for it where every real operation of the
kernel gives the same bits on both: that is the layer of the test (`CLFloat32.toHost_add`, … say it does for every
operation).
-/

namespace NumLeanNativeFalse

open NumLean NumLean.KernelLang NumLean.Tensor

/-- A host tensor on the device: one upload. -/
def dev32 {m : Nat} (x : Tensor Float32 (Fin m)) : Tensor (CL Float32) (Fin m) := Tensor.ofHost x
def dev64 {m : Nat} (x : Tensor Float (Fin m)) : Tensor (CL Float64) (Fin m) := Tensor.ofHost x

/-- The entries of a device tensor: one download. -/
def arr32 {m : Nat} (x : Tensor (CL Float32) (Fin m)) : Array Float32 := arr (Tensor.toHost x : Tensor Float32 (Fin m))
def arr64 {m : Nat} (x : Tensor (CL Float64) (Fin m)) : Array Float := arr (Tensor.toHost x : Tensor Float (Fin m))

/-- The inputs of a launch on the device: buffers of reals and of small arrays uploaded, buffers of integers kept as
they are (host storage, which a launch uploads). -/
def insToDev32 : (Γ : List Ty) → Ins Float32 Γ → Ins (CL Float32) Γ
  | [], _ => ()
  | _ :: Γ, (b, rest) =>
    (match b with
      | .scalar d x => .scalar d (Tensor.ofHost x)
      | .array d x => .array d (Tensor.ofHost x)
      | .ints st d r h z => .ints st d r h z
      | .u32s st d h => .u32s st d h
      | .u64s st d h => .u64s st d h, insToDev32 Γ rest)

def insToDev64 : (Γ : List Ty) → Ins Float Γ → Ins (CL Float64) Γ
  | [], _ => ()
  | _ :: Γ, (b, rest) =>
    (match b with
      | .scalar d x => .scalar d (Tensor.ofHost x)
      | .array d x => .array d (Tensor.ofHost x)
      | .ints st d r h z => .ints st d r h z
      | .u32s st d h => .u32s st d h
      | .u64s st d h => .u64s st d h, insToDev64 Γ rest)

/-- The parameters of a launch on the device. -/
def envToDev32 : (Γ : List Ty) → Env Float32 Γ → Env (CL Float32) Γ
  | [], _ => ()
  | .real :: Γ, (x, rest) => (OpenCLType.toDevice x, envToDev32 Γ rest)
  | .int :: Γ, (x, rest) => (x, envToDev32 Γ rest)
  | .bool :: Γ, (x, rest) => (x, envToDev32 Γ rest)
  | .uint false :: Γ, (x, rest) => (x, envToDev32 Γ rest)
  | .uint true :: Γ, (x, rest) => (x, envToDev32 Γ rest)
  | .iarr _ :: Γ, (x, rest) => (x, envToDev32 Γ rest)
  | .arr _ :: Γ, (x, rest) => (SmallTensor.ofFlat fun c => OpenCLType.toDevice (x.getFlat c), envToDev32 Γ rest)

def envToDev64 : (Γ : List Ty) → Env Float Γ → Env (CL Float64) Γ
  | [], _ => ()
  | .real :: Γ, (x, rest) => (OpenCLType.toDevice x, envToDev64 Γ rest)
  | .int :: Γ, (x, rest) => (x, envToDev64 Γ rest)
  | .bool :: Γ, (x, rest) => (x, envToDev64 Γ rest)
  | .uint false :: Γ, (x, rest) => (x, envToDev64 Γ rest)
  | .uint true :: Γ, (x, rest) => (x, envToDev64 Γ rest)
  | .iarr _ :: Γ, (x, rest) => (x, envToDev64 Γ rest)
  | .arr _ :: Γ, (x, rest) => (SmallTensor.ofFlat fun c => OpenCLType.toDevice (x.getFlat c), envToDev64 Γ rest)

/-- **A per-element kernel on the device against the semantics on the host**, at `Float32`: the launch
(`ElemKernel.runFlat` at `CL Float32`, NumLeanOpenCL's `KernelOps`) and `Kernel.evalTensor` from zeros. -/
def onDevice32 {out : Ty} (k : ElemKernel out) (params : Env Float32 k.sig.params) (ins : Ins Float32 k.sig.bufs)
    (gdims : List Nat) (what : String := "") : Outcome :=
  let spec := arr (k.toKernel.evalTensor params ins gdims (vec (axesSize gdims * out.outWidth) fun _ => 0))
  let d : Tensor (CL Float32) (Fin (axesSize gdims * out.outWidth)) :=
    k.runFlat (envToDev32 k.sig.params params) (insToDev32 k.sig.bufs ins) gdims
  compare32 spec (arr32 d) (if what.isEmpty then s!"Float32, {gdims}" else what)

/-- The same at `Float64`. -/
def onDevice64 {out : Ty} (k : ElemKernel out) (params : Env Float k.sig.params) (ins : Ins Float k.sig.bufs)
    (gdims : List Nat) (what : String := "") : Outcome :=
  let spec := arr (k.toKernel.evalTensor params ins gdims (vec (axesSize gdims * out.outWidth) fun _ => 0))
  let d : Tensor (CL Float64) (Fin (axesSize gdims * out.outWidth)) :=
    k.runFlat (envToDev64 k.sig.params params) (insToDev64 k.sig.bufs ins) gdims
  compare64 spec (arr64 d) (if what.isEmpty then s!"Float64, {gdims}" else what)

/-- **A per-element kernel on the device against its semantics on the device scalars** (`Kernel.evalTensor` at
`CL Float32`), for kernels with elementary functions: the semantics calls those of the device scalars, which run on
the host, or on the device with `NUMLEAN_OPENCL_SCALAR_FN=device`, one scalar kernel per call. -/
def onDeviceSem32 {out : Ty} (k : ElemKernel out) (params : Env Float32 k.sig.params) (ins : Ins Float32 k.sig.bufs)
    (gdims : List Nat) (what : String := "") : Outcome :=
  let pD := envToDev32 k.sig.params params
  let iD := insToDev32 k.sig.bufs ins
  let m := axesSize gdims * out.outWidth
  let spec : Tensor (CL Float32) (Fin m) := k.toKernel.evalTensor pD iD gdims (dev32 (vec m fun _ => 0))
  let d : Tensor (CL Float32) (Fin m) := k.runFlat pD iD gdims
  compare32 (arr32 spec) (arr32 d) (if what.isEmpty then s!"Float32, {gdims}, semantics on the device scalars" else what)

/-- The same at `Float64`. -/
def onDeviceSem64 {out : Ty} (k : ElemKernel out) (params : Env Float k.sig.params) (ins : Ins Float k.sig.bufs)
    (gdims : List Nat) (what : String := "") : Outcome :=
  let pD := envToDev64 k.sig.params params
  let iD := insToDev64 k.sig.bufs ins
  let m := axesSize gdims * out.outWidth
  let spec : Tensor (CL Float64) (Fin m) := k.toKernel.evalTensor pD iD gdims (dev64 (vec m fun _ => 0))
  let d : Tensor (CL Float64) (Fin m) := k.runFlat pD iD gdims
  compare64 (arr64 spec) (arr64 d) (if what.isEmpty then s!"Float64, {gdims}, semantics on the device scalars" else what)

/-- Whether the selected device computes in double precision (the line `fp64 …: yes` of its description). A kernel
at `Float64` stops the program on a device without it. -/
def hasFp64 : IO Bool := do
  let info ← try NumLean.OpenCL.deviceInfo catch _ => pure ""
  return (info.splitOn "\n").any fun l => l.startsWith "fp64" && l.endsWith "yes"

/-- Says in a result that the `Float64` half of a test did not run. -/
def noteFp64 : Outcome → Outcome
  | .holds d => .holds s!"{d}; Float32 only (the device has no fp64)"
  | o => o

end NumLeanNativeFalse
