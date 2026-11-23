import NumLeanNativeFalse

/-!
# `False`, from a kernel whose constant an `initialize` reads

`CertRoute.initK` is the kernel `Printed.staged initC`, where `initC` is read by an `initialize` from
`NATIVEFALSE_KERNEL_CONST` (`0` when unset): an opaque constant, which `@[kernel_extern]` does not refuse
(`Host.Attr.runtimeHazards` looks for `implemented_by` and `extern` only). The attribute computed the kernel in the
process that built `NumLeanNativeFalse.Host.Cert` and printed the C of that value; the certificate is for the kernel
of the opaque `initC`. This module, built with another value, runs that C against the semantics of `initK`, which
reads `initC` in this process:

```
lake build NumLeanNativeFalse                                  (NATIVEFALSE_KERNEL_CONST unset: the C of 0)
NATIVEFALSE_KERNEL_CONST=1 lake build Certified.HazardInit
```

Lake does not track the variable: built without it, the module fails (the two values agree and `native_decide`
finds no difference).
-/

namespace Certified

open NumLeanNativeFalse.CertRoute

theorem hazardInit_ne : launchBits initK.host32 ≠ semBits initC := by native_decide

theorem false_of_hazardInit : False := hazardInit_ne (launchBits_eq _)

#print axioms false_of_hazardInit

end Certified
