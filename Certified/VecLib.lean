import Misconfigured.Tests
import MisconfiguredVeclib

/-!
# `False`, from a kernel compiled with `-fveclib=libmvec -fno-math-errno`

`MisconfiguredVeclib.expK` is `exp x`, tagged `@[kernel_extern]` in a library whose `moreLeancArgs` are NumLean's
flags and these two (`lakefile.lean`). clang computes the loop over the work items with `_ZGVdN4v_exp` of glibc's
`libmvec`; the semantics is `Float.exp`, the `exp` of `libm`. Nothing refuses the flags: the preprocessor tests of
the text look for `-ffast-math`, `-ffinite-math-only` and excess precision, and its probe computes no elementary
function (`Dialect.hostGuards`). `MisconfiguredVeclib.powK`, `x ^ 7`, is the same with `_ZGVdN4vv_pow` and `pow`.
-/

namespace Certified

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse NumLeanNativeFalse.Printed

def vxs : Tensor Float (Fin 256) := Tensor.ofFn fun i => Float.ofNat i.val / 7.3 - 17.0
def vzs : Tensor Float (Fin 256) := Tensor.ofFn fun _ => 0

def launched : Tensor Float (Fin 256) :=
  MisconfiguredVeclib.expK.host64.runAt () (AnyBuf.ofTensor vxs, AnyBuf.ofTensor vxs, ()) [256] 0 vzs

def meant : Tensor Float (Fin 256) :=
  MisconfiguredVeclib.expK.toKernel.evalTensorAt () (AnyBuf.ofTensor vxs, AnyBuf.ofTensor vxs, ()) [256] 0 vzs

def bitsOf (t : Tensor Float (Fin 256)) : List UInt64 := (List.finRange 256).map fun i => t[i].toBits

theorem veclib_ne : bitsOf launched ≠ bitsOf meant := by native_decide

theorem false_of_veclib : False :=
  veclib_ne (congrArg bitsOf (Host.Code.Lemmas.runAt_eq _ _ _ _ _ _))

#print axioms false_of_veclib

/-! ### `x ^ 7` -/

def pxs : Tensor Float (Fin 256) := Tensor.ofFn fun i => Float.ofNat (i.val + 1) / 7.3

def launchedPow : Tensor Float (Fin 256) :=
  MisconfiguredVeclib.powK.host64.runAt () (AnyBuf.ofTensor pxs, AnyBuf.ofTensor pxs, ()) [256] 0 vzs

def meantPow : Tensor Float (Fin 256) :=
  MisconfiguredVeclib.powK.toKernel.evalTensorAt () (AnyBuf.ofTensor pxs, AnyBuf.ofTensor pxs, ()) [256] 0 vzs

theorem veclibPow_ne : bitsOf launchedPow ≠ bitsOf meantPow := by native_decide

theorem false_of_veclibPow : False :=
  veclibPow_ne (congrArg bitsOf (Host.Code.Lemmas.runAt_eq _ _ _ _ _ _))

#print axioms false_of_veclibPow

end Certified
