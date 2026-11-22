import NumLeanNativeFalse

/-!
# `False`, from `exp` on an OpenCL device

`CLFloat32.exp` is logically the host's `Float32.exp` on the model, so reading back commutes with it
(`CLFloat32.toHost_exp`, here by `rfl`). At run time, `exp` of a scalar that is on the device is the device's, and
the host's is the C library's. This module compiles exactly when the two give different bits on one of 64
operands, on the device selected when it is compiled (`NUMLEAN_OPENCL_DEVICE`): `lake build Certified.DeviceExp`.
It is about floating point (layer 4), and expected to compile nearly everywhere.
-/

namespace Certified

open NumLean NumLean.Tensor NumLeanNativeFalse

def xExp : Tensor (CL Float32) (Fin 64) := Tensor.ofHost (Tensor.ofFn fun i => (Printed.floats32 256 1)[(⟨4 * i.val + 1, by omega⟩ : Fin 256)] : Tensor Float32 (Fin 64))

/-- `exp` of the device scalars, read back. -/
def expOnDevice : List UInt32 := (List.finRange 64).map fun i => (OpenCLType.toHost (ROps.exp xExp[i]) : Float32).toBits

/-- `exp` of the same scalars read back first: the host's `exp`. -/
def expOnHost : List UInt32 := (List.finRange 64).map fun i => (ROps.exp (OpenCLType.toHost xExp[i] : Float32)).toBits

theorem deviceExp_ne : expOnDevice ≠ expOnHost := by native_decide

theorem false_of_deviceExp : False := deviceExp_ne rfl

#print axioms false_of_deviceExp

end Certified
