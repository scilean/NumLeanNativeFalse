import MisconfiguredTemplate

/-!
# The kernels of the `compile-flags` tests, meant to be compiled by GCC without `-ffp-contract=off`

`LEAN_CC=gcc lake build +MisconfiguredGcc.Kernels:c.o.export`. GCC ignores the pragmas of clang and fuses
`a * b + c` by default: the probe of the text must stop the program at the first launch.
-/

namespace MisconfiguredGcc

open NumLean NumLean.KernelLang

misconfigured_kernels

end MisconfiguredGcc
