import NumLeanNativeFalse

/-!
# `False`, from `exp`

`CLFloat32.exp` is logically the host's `Float32.exp` on the model, so reading back commutes with it
(`CLFloat32.toHost_exp`, here by `rfl`). At run time, `exp` of a scalar that is on the device is the device's, and
the host's is the C library's. This module compiles exactly when the two give different bits on one of 64
operands, on the machine it is compiled with: `lake build Certified.Exp`. Unlike the other proofs here, this one
is about floating point, and it is expected to compile nearly everywhere.
-/

namespace Certified

open KernelLang NumLean NumLeanNativeFalse

def obsExp {n : Nat} (x : (CL Float32)^[n]) : List UInt32 :=
  ((Tensor.toHost x : Float32^[n]).data.toArray.map (·.toBits)).toList

def xExp : (CL Float32)^[64] := Tensor.ofHost (Tensor.ofFn fun i => (RunCL32.floats 256 1)[4 * i.val + 1]! : Float32^[64])

/-- `exp` of the device scalars, read back. -/
def onDevice : List UInt32 := (List.finRange 64).map fun i => (OpenCLType.toHost (ROps.exp xExp[i]) : Float32).toBits

/-- `exp` of the same scalars read back first: the host's `exp`. -/
def onHost : List UInt32 := (List.finRange 64).map fun i => (ROps.exp (OpenCLType.toHost xExp[i] : Float32)).toBits

theorem exp_ne : onDevice ≠ onHost := by native_decide

theorem false_of_exp : False := exp_ne rfl

#print axioms false_of_exp

end Certified
