import Certified.DeviceFunction

/-!
# `False`, from `x / y` of device scalars on an OpenCL device without correctly rounded division

OpenCL allows 2.5 ulp for a `Float32` division and 3 ulp for a square root; a device says whether it rounds correctly
(`CL_FP_CORRECTLY_ROUNDED_DIVIDE_SQRT`). `CLFloat32.toHost_div` says that a quotient computed on the
device, read back, is the host's, on every device. **This module builds only on a
machine whose selected device does not round divisions correctly** (written on an Intel Iris Xe: "fp32 correctly
rounded divide/sqrt: no").
-/

namespace Certified

open NumLean NumLean.KernelLang NumLean.Tensor

/-- Entries of a device tensor: scalars that are on the device. -/
def dxs : Tensor (CL Float32) (Fin 1024) := Tensor.ofHost exs

/-- `x / y` on the device, read back. -/
def quotients (x y : Tensor (CL Float32) (Fin 1024)) : List UInt32 :=
  (List.finRange 1024).map fun i => (x[i] / y[i] : CLFloat32).toHost.toBits

/-- `x / y` on the host, of the operands read back. -/
def hostQuotients (x y : Tensor (CL Float32) (Fin 1024)) : List UInt32 :=
  (List.finRange 1024).map fun i => ((x[i] : CLFloat32).toHost / (y[i] : CLFloat32).toHost).toBits

theorem quotients_eq (x y : Tensor (CL Float32) (Fin 1024)) : quotients x y = hostQuotients x y :=
  List.map_congr_left fun i _ => congrArg Float32.toBits (CLFloat32.toHost_div x[i] y[i])

def dys : Tensor (CL Float32) (Fin 1024) :=
  Tensor.ofHost (Tensor.ofFn fun i => Float32.ofNat (i.val * 7919 % 1013) + 0.7 : Tensor Float32 (Fin 1024))

theorem deviceDivision_ne : quotients dxs dys ≠ hostQuotients dxs dys := by native_decide

theorem false_of_deviceDivision : False := deviceDivision_ne (quotients_eq dxs dys)

#print axioms false_of_deviceDivision

end Certified
