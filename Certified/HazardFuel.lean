import NumLeanNativeFalse

/-!
# `False`, from a kernel that `@[kernel_extern]` accepts though it reaches `fitsWord`

`CertRoute.fuelK` is the kernel `Printed.staged c` whose constant `c` is `CertRoute.nativeC` reached through
`nativeC` behind an erased proof about `fuelBig`, whose closure takes the walk past its fuel of `1000000` steps. `nativeC` is `0` for the logic and `1` for compiled code (it reads `fitsWord`, the constant `true` at run
time). Since NumLean `914bfce7` the attribute refuses a kernel that reaches `fitsWord` (`Host.Attr.runtimeHazards`),
but not by this route: it computed the kernel with the interpreter, printed the C of `1` and certified it for the
kernel of the logic, whose constant is `0`.
-/

namespace Certified

open NumLeanNativeFalse.CertRoute

theorem hazardFuel_ne : launchBits fuelK.host32 ≠ semBits 0 := by native_decide

theorem false_of_hazardFuel : False :=
  hazardFuel_ne ((launchBits_eq _).trans (congrArg semBits fuelC_eq))

#print axioms false_of_hazardFuel

end Certified
