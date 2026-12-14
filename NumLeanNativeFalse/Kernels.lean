import NumLean
import NumLean.Kernel.Host.Extern.Attr

/-!
# Kernels compiled to C for the tests

`@[kernel_extern]` prints the C of a kernel and compiles it into the C of this module. This module is in a
precompiled library (`lakefile.lean`), so the interpreter of Lean finds that C too: a proof by `native_decide`
(`Certified/`) runs it.
-/

namespace NumLeanNativeFalse.Kernels

open NumLean NumLean.KernelLang

/-- `out[i] = x[idx[i]]`: a gather through a buffer of integers. -/
@[kernel_extern] def gather : ElemKernel .real := kernel% [idx : int, x] =>
  return x[idx[gid]]

/-- `out[i] = idx[i]`, as a real: what the kernel reads of a buffer of integers, and nothing else. -/
@[kernel_extern] def readInts : ElemKernel .real := kernel% [idx : int] =>
  return real(idx[gid])

/-- `out[i] = t[i]`, as a real: the same for unsigned 32-bit integers. -/
@[kernel_extern] def readU32 : ElemKernel .real := kernel% [t : u32] =>
  return ureal(t[gid])

/-- `out[i] = x[i]`: a copy. -/
@[kernel_extern] def copy : ElemKernel .real := kernel% [x] =>
  return x[gid]

end NumLeanNativeFalse.Kernels
