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

-- NumLean at the commit NumLeanOpenCL's `kernel-port` is built on (`a75bfca7`: master `2a7cb368` and
-- `KernelOps.runNewCovered`). Required here, before NumLeanOpenCL, because NumLeanOpenCL requires NumLean from a local
-- path (`../NumLean-kp-stable`) until that branch is merged: the root's requirement wins.
require NumLean from git "git@github.com:scilean/NumLean.git" @ "a75bfca74ac4cd81af9df7fdbecf409dab71cabc"

-- The OpenCL backend: NumLean's kernel language launched on a device (`kernel-port`).
require NumLeanOpenCL from git "git@github.com:scilean/NumLeanOpenCL.git" @ "kernel-port"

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
