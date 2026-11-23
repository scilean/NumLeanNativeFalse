import Lake
open System Lake DSL

package NumLeanNativeFalse where
  version := v!"0.1.0"
  -- `compiler.extract_closed false`: a test is a closed term (`launch …` of constants); extracted, it would be
  -- computed when its module is loaded, not when the test runs, and a test that reads outside a buffer would then
  -- crash every program and every `native_decide` that imports the module.
  leanOptions := #[⟨`backward.do.legacy, false⟩, ⟨`compiler.extract_closed, false⟩]
  -- as NumLean: `fma` inline, and never a fused `a * b + c` in compiled Lean code. The C of a kernel tagged
  -- `@[kernel_extern]` here is compiled with these flags (it lives in the C of the module that tags it).
  -- A result file records them (`NumLeanNativeFalse.Report.compileFlags`): keep the two in step.
  moreLeancArgs := #["-mfma", "-ffp-contract=off"]

-- NumLean `master` at 914bfce7 (the kernel port), the commit NumLeanOpenCL requires. The tests import NumLean
-- directly, so it is required here too, at the same commit.
require NumLean from git "git@github.com:scilean/NumLean.git" @ "914bfce7c65660863b97e92b02f165bef8a94189"

-- The OpenCL backend: NumLean's kernel language launched on a device (`main` at 5bcacd4, the kernel port).
require NumLeanOpenCL from git "git@github.com:scilean/NumLeanOpenCL.git" @ "5bcacd41f5e299cba8fd02343fa7691926639ac9"

/-- The native library of NumLeanOpenCL (built in its package), for executables. -/
def nativeLinkArgs : Array String :=
  let dir := (__dir__ / ".lake" / "packages" / "NumLeanOpenCL" / ".lake" / "build" / "lib").toString
  #[s!"-L{dir}", "-lNumLeanOpenCLNative", s!"-Wl,-rpath,{dir}"]

/-- The tests: one module per gap. Precompiled: the C of a kernel tagged `@[kernel_extern]` exists only in the C of
its module, and a proof by `native_decide` (`Certified/`) runs it through the interpreter, which finds it only in a
shared library. -/
@[default_target]
lean_lib NumLeanNativeFalse where
  precompileModules := true

/-- The runner: `lake exe nativefalse`. -/
@[default_target]
lean_exe nativefalse where
  root := `Main
  moreLinkArgs := nativeLinkArgs

/-- Proofs of `False` by `native_decide`, one module each: `lake build Certified.ForgedCompiled`. Not a default
target: a proof that depends on the machine (its CPU, its C library) would fail the build elsewhere. -/
lean_lib Certified where

/-- Kernels compiled with the flags a downstream package might choose: `-ffast-math` after NumLean's
`-ffp-contract=off`. NumLean says a downstream package must use its flags (its `README.md`); nothing checks it.
The runner imports its tests; the library `NumLeanNativeFalse` does not (it is precompiled, this one is not). -/
lean_lib Misconfigured where
  roots := #[`Misconfigured.Tests]
  globs := #[.submodules `Misconfigured]
  moreLeancArgs := #["-mfma", "-ffast-math"]

/-- The same kernels with `-ffp-contract=fast`: clang does not let a pragma turn off this contraction. -/
lean_lib MisconfiguredContract where
  roots := #[`MisconfiguredContract.Kernels]
  moreLeancArgs := #["-mfma", "-ffp-contract=fast"]

/-- The same kernels with `-ffinite-math-only`. -/
lean_lib MisconfiguredFinite where
  roots := #[`MisconfiguredFinite.Kernels]
  moreLeancArgs := #["-mfma", "-ffinite-math-only"]

/-- The same kernels with `-ffast-math`, to be compiled by GCC: `LEAN_CC=gcc lake build MisconfiguredGcc` before the
runner is built (Lake does not track the compiler; a test reads which compiler built the object file). -/
lean_lib MisconfiguredGcc where
  roots := #[`MisconfiguredGcc.Kernels]
  moreLeancArgs := #["-mfma", "-ffast-math"]
