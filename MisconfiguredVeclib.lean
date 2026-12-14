import NumLean
import MisconfiguredTemplate

/-!
# The kernels of the `compile-flags` tests, compiled with `-fveclib=libmvec -fno-math-errno`

clang then vectorises the loop over the work items of a kernel that calls `exp`, `log`, `sin`, `cos` or `pow` with
the functions of glibc's `libmvec`, which are not the ones of `libm` (up to 4 units in the last place). No macro
announces the flags, they change no operation of the probe (`Dialect.hostGuards` computes `+ - * /` and comparisons
only), and `lake build` has no objection. Not part of the runner (it needs `libmvec`): the program
`nativefalse-veclib` and `Certified/VecLib.lean` use it.
-/

namespace MisconfiguredVeclib

open NumLean NumLean.KernelLang

misconfigured_kernels

end MisconfiguredVeclib
