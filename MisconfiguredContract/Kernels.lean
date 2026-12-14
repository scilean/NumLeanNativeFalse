import MisconfiguredTemplate

/-!
# The kernels of the `compile-flags` tests, compiled with `-ffp-contract=fast`

clang does not let the pragma of NumLean's text (`clang fp contract(off)`) turn this contraction off, and no macro
announces it: the probe of the text (`Dialect.hostGuards`) must stop the program at the first launch.
-/

namespace MisconfiguredContract

open NumLean NumLean.KernelLang

misconfigured_kernels

end MisconfiguredContract
