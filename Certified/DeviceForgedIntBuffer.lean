import NumLeanNativeFalse

/-!
# `False`, from a forged buffer of integers on an OpenCL device

`Forged.forgedInts` (elements `1`, a storage of zeros) read by `Kernels.readInts` on device tensors: the semantics
reads the elements, the device the storage, which the launch uploads. `KernelOps.run_eq` at `CL Float32` holds by
`rfl`. No floating-point arithmetic beyond the constants: every device gives this proof. It runs the device when
it is compiled: `lake build Certified.DeviceForgedIntBuffer`.
-/

namespace Certified

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse NumLeanNativeFalse.Forged NumLeanNativeFalse.Kernels

def obsDev {n : Nat} (x : Tensor (CL Float32) (Fin n)) : List UInt32 :=
  (arr (Tensor.toHost x : Tensor Float32 (Fin n))).toList.map (·.toBits)

theorem deviceForgedInts_ne :
    obsDev (readInts.toKernel.run (R := CL Float32) () (forgedInts (CL Float32), ()) [4] (Tensor.ofFn fun _ => 0 : Tensor (CL Float32) (Fin 4))
        (ElemKernel.Lemmas.independent_toKernel readInts () _ [4] _)) ≠
      obsDev (readInts.toKernel.evalTensor (R := CL Float32) () (forgedInts (CL Float32), ()) [4]
        (Tensor.ofFn fun _ => 0 : Tensor (CL Float32) (Fin 4))) := by
  native_decide

theorem false_of_deviceForgedIntBuffer : False :=
  deviceForgedInts_ne (congrArg obsDev (KernelOps.run_eq _ _ _ _ _ _))

#print axioms false_of_deviceForgedIntBuffer

end Certified
