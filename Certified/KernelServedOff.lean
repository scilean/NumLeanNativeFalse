import NumLeanNativeFalse.Host.Jit

/-! `Host.Jit.kernelServed hostScalar64 k` is `false` in a process without a C compiler. Here the process that elaborates
this module is told of a compiler that does not exist (`Host.Jit.ccSet`, a safe `BaseIO` action; `NUMLEAN_CC` in the
environment, or `NUMLEAN_JIT=off`, does the same). -/

namespace Certified

open NumLean NumLean.KernelLang NumLeanNativeFalse.JitTests

run_cmd Host.Jit.ccSet "/nonexistent/cc\n-"

theorem served_off : Host.Jit.kernelServed (R := Float) hostScalar64 servedKernel = false := by native_decide

end Certified
