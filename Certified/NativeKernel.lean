import NumLeanNativeFalse

/-!
# `False`, from the attribute's own certificate

`CertRoute.nativeK` is a kernel with the constant `nativeC`, which is `0` for the logic (`nativeC_eq`) and `1` for
the compiled code of NumLean (`fitsWord` is the constant `true` at run time; a documented belief). `@[kernel_extern]`
computed the kernel with the interpreter, which calls that compiled code, printed the C of the constant `1`, and
declared its certificate for the kernel `nativeK` of the logic. The launch is the semantics of that kernel
(`launchBits_eq`), and the semantics of the kernel of the constant `0` gives other bits (`launch_ne`, decided by
running both).
-/

namespace Certified

open NumLeanNativeFalse.CertRoute

theorem launch_ne : launchBits () ≠ semBits 0 := by native_decide

theorem false_of_nativeKernel : False :=
  launch_ne (launchBits_eq.trans (congrArg semBits nativeC_eq))

#print axioms false_of_nativeKernel

end Certified
