import MisconfiguredTemplate

/-!
# The kernels of the `compile-flags` tests, registered with `-ffp-contract=fast`

clang does not let the pragma of NumLean's text (`clang fp contract(off)`) turn this contraction off, and no macro
announces it: the probe of the text (`Dialect.hostGuards`) must stop the program at the first launch.
-/

namespace MisconfiguredContract

open Misconfigured.Template

kernel_precompile mulAdd, addSub, isNaN, addZero, sumLoop, maxK, infSub, expK, powK at Float32, Float64
kernel_precompile mulAdd, addSub, isNaN, addZero, sumLoop, maxK, infSub, expK, powK at Float32, Float64 (target "avx2,fma")

end MisconfiguredContract
