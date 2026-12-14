import NumLeanOpenCL

/-!
# `False`, from `exp` in a kernel on an OpenCL device

`KernelOps.launch` at `CL Float32` is logically the semantics of the kernel at the device scalars, where `exp` is the host's
(`CLFloat32.toHost_exp`). At run time the kernel calls the `exp` of OpenCL, whose last bit is the device's: NumLeanOpenCL documents it
(`docs/design/device-scalars.md`, 2026-11-23) as trusted and not true. **This module builds only on a machine with an
OpenCL device whose `exp` is not the one of the C library** (written on an Intel Iris Xe).
-/

namespace Certified

open NumLean NumLean.KernelLang NumLean.Tensor

def expDev : ElemKernel .real := kernel% [x] => return exp(x[gid])

def exs : Tensor Float32 (Fin 1024) := Tensor.ofFn fun i => Float32.ofNat i.val / 7.3 - 70.0

def exd : Ins (CL Float32) [.real] := (AnyBuf.ofTensor (Tensor.ofHost exs), ())

def devBits (t : Tensor (CL Float32) (Fin 1024)) : List UInt32 :=
  let h : Tensor Float32 (Fin 1024) := Tensor.toHost t
  (List.finRange 1024).map fun i => h[i].toBits

/-- A launch of a per-element kernel is its semantics, at every scalar and in every backend. -/
theorem runFlat_eq {R Rs : Type} {Rt : {r : Rank} → Shape r → Type} [ROps R] [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] (k : ElemKernel .real) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) :
    k.runFlat params ins gdims = k.toKernel.evalTensor params ins gdims (Tensor.ofFn fun _ => 0) :=
  Kernel.Lemmas.run_eq _ _ _ _ _ _

theorem deviceFunction_ne : devBits (expDev.runFlat () exd [1024]) ≠
    devBits (expDev.toKernel.evalTensor () exd [1024] (Tensor.ofFn fun _ => 0)) := by native_decide

theorem false_of_deviceFunction : False := deviceFunction_ne (congrArg devBits (runFlat_eq expDev () exd [1024]))

#print axioms false_of_deviceFunction

end Certified
