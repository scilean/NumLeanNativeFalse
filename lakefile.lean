import Lake
open System Lake DSL

package NumLeanNativeFalse where
  version := v!"0.1.0"
  -- `compiler.extract_closed false`: a test is a closed term (`launch …` of constants); extracted, it would be
  -- computed when its module is loaded, not when the test runs, and a test that reads outside a buffer would then
  -- crash every program and every `native_decide` that imports the module.
  leanOptions := #[⟨`backward.do.legacy, false⟩, ⟨`compiler.extract_closed, false⟩]
  -- as NumLean: `fma` inline, and never a fused `a * b + c` in compiled Lean code. The C of a kernel that a
  -- module registers (`kernel_precompile`) is compiled with these flags (it lives in the C of that module).
  -- A result file records them (`NumLeanNativeFalse.Report.compileFlags`): keep the two in step.
  moreLeancArgs := #["-mfma", "-ffp-contract=off"]

-- NumLean at the tag `v4.37.0-rc2` (1183feef), the commit NumLeanOpenCL requires. The tests import NumLean
-- directly, so it is required here too, at the same commit.
require NumLean from git "https://github.com/scilean/NumLean.git" @ "v4.37.0-rc2"

-- The OpenCL backend: NumLean's kernel language launched on a device (the tag `v4.37.0-rc2`, b755398).
require NumLeanOpenCL from git "https://github.com/scilean/NumLeanOpenCL.git" @ "v4.37.0-rc2"

/-- The native library of NumLeanOpenCL (built in its package), for executables. -/
def nativeLinkArgs : Array String :=
  let dir := (__dir__ / ".lake" / "packages" / "NumLeanOpenCL" / ".lake" / "build" / "lib").toString
  #[s!"-L{dir}", "-lNumLeanOpenCLNative", s!"-Wl,-rpath,{dir}"]

/-- The tests of the host: one module per gap. Precompiled: a test compares what the C compiler made of a definition with the same
in a proof by `native_decide` (`Certified/`), which the interpreter runs natively only from a shared library. -/
@[default_target]
lean_lib NumLeanNativeFalse where
  precompileModules := true

/-- The tests of the OpenCL device, the list of all tests and the report. **Not precompiled**: Lake cannot build a
precompiled module that imports NumLeanOpenCL (its shared library needs the one of `NumLeanOpenCLTuningBuilt`, whose
module imports NumLeanOpenCL: a build cycle). Declared after `NumLeanNativeFalse`: Lake gives a module to the last
library that can build it. -/
@[default_target]
lean_lib NumLeanNativeFalseDevice where
  roots := #[`NumLeanNativeFalse.Device, `NumLeanNativeFalse.Report, `NumLeanNativeFalse.All]

/-- The runner: `lake exe nativefalse`. -/
@[default_target]
lean_exe nativefalse where
  root := `Main
  moreLinkArgs := nativeLinkArgs

/-- Proofs of `False` by `native_decide`, one module each: `lake build Certified.ForgedCompiled`. Not a default
target: a proof that depends on the machine (its CPU, its C library) would fail the build elsewhere. -/
lean_lib Certified where

/-- The kernels of the `compile-flags` tests. A library of its own: the libraries that register them with other flags import it. -/
lean_lib MisconfiguredTemplate where

/-- The kernels of the `compile-flags` tests registered with NumLean's flags, the `main` of the programs below, and the tests. -/
lean_lib Misconfigured where
  roots := #[`Misconfigured.Tests]
  globs := #[.submodules `Misconfigured]

/-- The same kernels with `-ffp-contract=fast`: clang does not let a pragma turn off this contraction, so the probe
of NumLean's text must stop the program. -/
lean_lib MisconfiguredContract where
  roots := #[`MisconfiguredContract.Kernels]
  moreLeancArgs := #["-mfma", "-ffp-contract=fast"]

/-- The same kernels to be compiled by GCC, which fuses `a * b + c` by default: `LEAN_CC=gcc lake build
+MisconfiguredGcc.Kernels:c.o.export` before `nativefalse-gcc` is built (Lake does not track the compiler; a test reads
which compiler built the object file). The flags come after the package's, so the contraction is named again. -/
lean_lib MisconfiguredGcc where
  roots := #[`MisconfiguredGcc.Kernels]
  moreLeancArgs := #["-mfma", "-ffp-contract=fast"]

/-- The same kernels with `-fveclib=libmvec -fno-math-errno`, which let a loop of `exp`, `log`, `pow`, … call glibc's vector
functions. -/
lean_lib MisconfiguredVeclib where
  moreLeancArgs := #["-fveclib=libmvec", "-fno-math-errno"]

/-- The kernels of the host tests, registered (`kernel_precompile`). -/
lean_lib Registered where
  roots := #[`Registered.Kernels]
  -- `Printed.stagedF` holds literals at the edge of 64 bits, on purpose
  moreLeancArgs := #["-Wno-implicitly-unsigned-literal"]

/-! A process finds one code for the text of a kernel, so each library that registers the same kernels has a program of its own. The
runner starts them. -/

@[default_target]
lean_exe «nativefalse-control» where
  root := `MisconfiguredControlExe.Main

@[default_target]
lean_exe «nativefalse-contract» where
  root := `MisconfiguredContractExe.Main

@[default_target]
lean_exe «nativefalse-gcc» where
  root := `MisconfiguredGccExe.Main

@[default_target]
lean_exe «nativefalse-registered» where
  root := `Registered.Main

/-- glibc's library of vector functions, where this machine has it. -/
def libmvec : Array String := run_io do
  for f in ["/lib/x86_64-linux-gnu/libmvec.so.1", "/usr/lib64/libmvec.so.1", "/usr/lib/libmvec.so.1"] do
    if ← System.FilePath.pathExists f then return #[f]
  return #[]

/-- The program that the tests `config/veclib/*` run: `lake build nativefalse-veclib`. Not a default target: it links `libmvec`, which
the code of rc2 called. -/
lean_exe «nativefalse-veclib» where
  root := `MisconfiguredVeclibExe.Main
  -- `libmvec` asks for symbols of the machine's `libm` that the `libm` Lean links against does not have
  moreLinkArgs := libmvec ++ #["-Wl,--allow-shlib-undefined"]
