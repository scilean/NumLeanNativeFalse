import MisconfiguredTemplate

/-!
# The kernels of the `compile-flags` tests, meant to be compiled by GCC without `-ffp-contract=off`

`LEAN_CC=gcc lake build +MisconfiguredGcc.Kernels:c.o.export`. GCC ignores the pragmas of clang and fuses
`a * b + c` by default: the probe of the text must stop the program at the first launch.
-/

namespace MisconfiguredGcc

open Misconfigured.Template

kernel_precompile mulAdd, addSub, isNaN, addZero, sumLoop, maxK, infSub, expK, powK at Float32, Float64
kernel_precompile mulAdd, addSub, isNaN, addZero, sumLoop, maxK, infSub, expK, powK at Float32, Float64 (target "avx2,fma")

end MisconfiguredGcc
