import Lake
open System Lake DSL

package NumLeanNativeFalse where
  version := v!"0.1.0"
  leanOptions := #[⟨`backward.do.legacy, false⟩]
  -- as NumLean, NumLeanOpenCL and NumLeanKernel: `fma` inline, and never a fused `a * b + c` in compiled Lean code.
  -- A result file records these flags (`NumLeanNativeFalse.Report.compileFlags`): keep the two in step.
  moreLeancArgs := #["-mfma", "-ffp-contract=off"]

-- NumLeanKernel brings NumLeanOpenCL and NumLean at the commits it pins (`lean-toolchain` here must be theirs).
-- When NumLeanKernel is part of NumLean this becomes a requirement of NumLean and NumLeanOpenCL.
require NumLeanKernel from git "git@github.com:scilean/NumLeanKernel.git" @ "192e554403c8697689789413364aa3ded9ee4931"

/-- The native libraries of NumLean and NumLeanOpenCL (built in their packages), for executables. -/
def nativeLinkArgs : Array String :=
  let dir (pkg : String) := (__dir__ / ".lake" / "packages" / pkg / ".lake" / "build" / "lib").toString
  #[s!"-L{dir "NumLean"}", "-lNumLeanNative", s!"-Wl,-rpath,{dir "NumLean"}",
    s!"-L{dir "NumLeanOpenCL"}", "-lNumLeanOpenCLNative", s!"-Wl,-rpath,{dir "NumLeanOpenCL"}"]

/-- The tests: one module per targeted declaration. -/
@[default_target]
lean_lib NumLeanNativeFalse where

/-- The runner: `lake exe nativefalse`. It needs no OpenCL device to build. -/
@[default_target]
lean_exe nativefalse where
  root := `Main
  moreLinkArgs := nativeLinkArgs

/-- Proofs of `False` by `native_decide`, one module each: `lake build Certified.ManyArguments`. Building one runs
the launch, so it needs an OpenCL device **at compile time**; not a default target. -/
lean_lib Certified where
