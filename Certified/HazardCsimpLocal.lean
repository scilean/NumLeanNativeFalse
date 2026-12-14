import NumLeanNativeFalse.Host.Cert

/-!
# `False`, from a kernel that `@[kernel_extern]` accepts though its code reaches `fitsWord`

`localC := lcZero` is `0`. It is compiled in a section with the local `@[csimp]` lemma `lcZero = nativeC`, so its code is `1`
(`nativeC` reads `fitsWord`). The attribute runs after the section, and its walk (`Host.Attr.runtimeHazards`) asks for the
replacements that are active then.
So the C of the kernel with the constant `1` is certified for the kernel with the constant `0`.
-/

namespace Certified

open NumLeanNativeFalse.CertRoute

theorem hazardCsimpLocal_ne : launchBits csimpLocalK.host32 ≠ semBits 0 := by native_decide

theorem false_of_hazardCsimpLocal : False :=
  hazardCsimpLocal_ne ((launchBits_eq _).trans (congrArg semBits localC_eq))

#print axioms false_of_hazardCsimpLocal

end Certified
