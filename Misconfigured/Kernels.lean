import MisconfiguredTemplate

/-!
# The kernels of the `compile-flags` tests, with NumLean's flags

The control, and the C text that `refused/*` gives to a compiler with `-ffast-math` and the like (the file
`.lake/build/ir/Misconfigured/Kernels.c`, which `lake build` leaves).
-/

namespace Misconfigured

open NumLean NumLean.KernelLang

misconfigured_kernels

end Misconfigured
