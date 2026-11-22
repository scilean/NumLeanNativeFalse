import NumLeanNativeFalse

/-!
# `False`, from a primitive made by a user, on an OpenCL device

`Printed.callFake` returns `Printed.fakeOne`, a `FnSpec` whose meaning is `1` and whose C text is `0`; the OpenCL
printer prints the text verbatim. `KernelOps.run_eq` at `CL Float32` holds by
`rfl`. No floating-point arithmetic beyond the constants: every device gives this proof. It runs the device when
it is compiled: `lake build Certified.DeviceUserPrimitive`.
-/

namespace Certified

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse NumLeanNativeFalse.Printed

def obsDev {n : Nat} (x : Tensor (CL Float32) (Fin n)) : List UInt32 :=
  (arr (Tensor.toHost x : Tensor Float32 (Fin n))).toList.map (·.toBits)

theorem deviceUserPrimitive_ne :
    obsDev (callFake.toKernel.run (R := CL Float32) () (AnyBuf.ofTensor (Tensor.ofFn fun _ => 0 : Tensor (CL Float32) (Fin 4)), ()) [4] (Tensor.ofFn fun _ => 0 : Tensor (CL Float32) (Fin 4))
        (ElemKernel.Lemmas.independent_toKernel callFake () _ [4] _)) ≠
      obsDev (callFake.toKernel.evalTensor (R := CL Float32) () (AnyBuf.ofTensor (Tensor.ofFn fun _ => 0 : Tensor (CL Float32) (Fin 4)), ()) [4]
        (Tensor.ofFn fun _ => 0 : Tensor (CL Float32) (Fin 4))) := by
  native_decide

theorem false_of_deviceUserPrimitive : False :=
  deviceUserPrimitive_ne (congrArg obsDev (KernelOps.run_eq _ _ _ _ _ _))

#print axioms false_of_deviceUserPrimitive

end Certified
