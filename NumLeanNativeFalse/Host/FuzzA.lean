import NumLeanNativeFalse.FuzzCmd

/-!
# Random kernels, seeds 1 to 50

`fuzz_kernels` (`FuzzCmd.lean`) declares a compiled kernel per seed when this module is compiled. The kernels are
float-free (`Gen.lean`): integers, branches, loops, loads, `real(i % 4096)`.
-/

namespace NumLeanNativeFalse.Fuzz

open NumLean NumLean.KernelLang

fuzz_kernels tableA 1 50

end NumLeanNativeFalse.Fuzz
