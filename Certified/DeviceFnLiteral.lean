import NumLeanNativeFalse

/-!
# `False`, from `exp` of a literal on an OpenCL device

Since NumLeanOpenCL `4996648` the elementary functions of the device scalars are the device's own function
`devFn f`, opaque and without a law: the belief is that every evaluation of `exp x` on the device gives the same
bits. `DeviceLibOps.litFns` is a kernel whose work item `0` returns `exp(0.7)`. Its launch is the semantics on the
device scalars (`KernelOps.launch_eq`, through `Kernel.Lemmas.run_eq`), where `exp` is `devFn .exp`, evaluated by
the device at run time. The device compiler folds `exp(0.7)` when it builds the kernel, with other bits.

This module compiles exactly when the two differ on the device selected when it is compiled
(`NUMLEAN_OPENCL_DEVICE`): `lake build Certified.DeviceFnLiteral`. It does on the NVIDIA RTX 5070 Ti
(driver 580.196.07).
-/

namespace Certified

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse NumLeanNativeFalse.DeviceLibOps

def litIns : Ins (CL Float32) litFns.sig.bufs := (AnyBuf.ofTensor (dev32 (marks p32 24)), ())

/-- The work item `0` of the launch: `exp(0.7)` as the device compiler built it. -/
def launched : UInt32 := (arr32 (litFns.runFlat () litIns [24]))[0]!.toBits

/-- The work item `0` of the semantics on the device scalars: `devFn .exp 0.7`, evaluated by the device. -/
def semantic : UInt32 :=
  (arr32 (litFns.toKernel.evalTensor () litIns [24]
    (Tensor.ofFn fun _ => 0 : Tensor (CL Float32) (Fin (axesSize [24] * Ty.real.outWidth)))))[0]!.toBits

theorem launched_ne : launched ≠ semantic := by native_decide

theorem launched_eq : launched = semantic := by
  unfold launched semantic ElemKernel.runFlat
  exact congrArg (fun t => (arr32 t)[0]!.toBits) (Kernel.Lemmas.run_eq _ _ _ _ _ _)

theorem false_of_deviceFnLiteral : False := launched_ne launched_eq

#print axioms false_of_deviceFnLiteral

end Certified
