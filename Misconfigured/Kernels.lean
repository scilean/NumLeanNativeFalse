import MisconfiguredTemplate

/-!
# The kernels of the `compile-flags` tests, registered with NumLean's flags

The control (the program `nativefalse-control`), and the C text that `refused/*` gives to a compiler with `-ffast-math` and the
like (the file `.lake/build/ir/Misconfigured/Kernels.c`, which `lake build` leaves).
-/

namespace Misconfigured.Registered

open Misconfigured.Template

kernel_precompile mulAdd, addSub, isNaN, addZero, sumLoop, maxK, infSub, expK, powK at Float32, Float64
kernel_precompile mulAdd, addSub, isNaN, addZero, sumLoop, maxK, infSub, expK, powK at Float32, Float64 (target "avx2,fma")

end Misconfigured.Registered
