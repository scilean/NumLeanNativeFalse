import NumLeanNativeFalse.FuzzCmd

/-!
# Random kernels, seeds 151 to 250

`fuzz_kernels` (`FuzzCmd.lean`) declares a compiled kernel per seed when this module is compiled. The kernels are
float-free (`Gen.lean`): integers, branches, loops, loads, `real(i % 4096)`.
-/

namespace NumLeanNativeFalse.Fuzz

open NumLean NumLean.KernelLang

fuzz_kernels tableC 151 100

end NumLeanNativeFalse.Fuzz
