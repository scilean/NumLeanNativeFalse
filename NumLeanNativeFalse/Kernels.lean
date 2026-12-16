import NumLean

/-!
# Kernels of the tests

Plain per-element kernels: their C is compiled when they are launched.
-/

namespace NumLeanNativeFalse.Kernels

open NumLean NumLean.KernelLang

/-- `out[i] = x[idx[i]]`: a gather through a buffer of integers. -/
def gather : ElemKernel .real := kernel% [idx : int, x] =>
  return x[idx[gid]]

/-- `out[i] = idx[i]`, as a real: what the kernel reads of a buffer of integers, and nothing else. -/
def readInts : ElemKernel .real := kernel% [idx : int] =>
  return real(idx[gid])

/-- `out[i] = t[i]`, as a real: the same for unsigned 32-bit integers. -/
def readU32 : ElemKernel .real := kernel% [t : u32] =>
  return ureal(t[gid])

/-- `out[i] = x[i]`: a copy. -/
def copy : ElemKernel .real := kernel% [x] =>
  return x[gid]

end NumLeanNativeFalse.Kernels
