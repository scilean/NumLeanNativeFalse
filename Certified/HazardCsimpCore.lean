import NumLeanNativeFalse.Host.Cert

/-!
# `False`, from a kernel that `@[kernel_extern]` accepts though its code reaches `fitsWord`

`coreC := Int.sign 5 - 1` is `0`. Where it is compiled, a `@[csimp]` lemma (proved: `nativeC = 0`) replaces `Int.sign` by
a function that adds `nativeC`, which is `1` for compiled code (it reads `fitsWord`). The walk of `@[kernel_extern]`
(`Host.Attr.runtimeHazards`) skips the constants of `Init`, `Std` and `Lean` before it looks for their replacements.
So the C of the kernel with the constant `1` is certified for the kernel with the constant `0`.
-/

namespace Certified

open NumLeanNativeFalse.CertRoute

theorem hazardCsimpCore_ne : launchBits csimpCoreK.host32 ≠ semBits 0 := by native_decide

theorem false_of_hazardCsimpCore : False :=
  hazardCsimpCore_ne ((launchBits_eq _).trans (congrArg semBits coreC_eq))

#print axioms false_of_hazardCsimpCore

end Certified
