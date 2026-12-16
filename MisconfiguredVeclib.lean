import MisconfiguredTemplate

/-!
# The kernels of the `compile-flags` tests, registered with `-fveclib=libmvec -fno-math-errno`

clang may then vectorise a loop that calls `exp`, `log`, `sin`, `cos` or `pow` with the functions of glibc's `libmvec`, which are
not the ones of `libm` (up to 4 units in the last place), and no macro announces the flags. NumLean rc2 ran that code
(`Certified.VecLib`); since `e832bf97` and `fe9a4fad` the text hides the calls from the compiler. Not part of the
default build (it needs `libmvec`): the program `nativefalse-veclib`.
-/

namespace MisconfiguredVeclib

open Misconfigured.Template

kernel_precompile mulAdd, addSub, isNaN, addZero, sumLoop, maxK, infSub, expK, powK at Float32, Float64
kernel_precompile mulAdd, addSub, isNaN, addZero, sumLoop, maxK, infSub, expK, powK at Float32, Float64 (target "avx2,fma")

end MisconfiguredVeclib
