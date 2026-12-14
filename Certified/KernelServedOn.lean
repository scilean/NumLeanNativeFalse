import NumLeanNativeFalse.Host.Jit

/-! `Host.Jit.kernelServed hostScalar64 k` is `true` in a process with a C compiler (the clang of Lean). -/

namespace Certified

open NumLean NumLean.KernelLang NumLeanNativeFalse.JitTests

theorem served_on : Host.Jit.kernelServed (R := Float) hostScalar64 servedKernel = true := by native_decide

end Certified
