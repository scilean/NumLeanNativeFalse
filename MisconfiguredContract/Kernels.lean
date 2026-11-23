import NumLean
import NumLean.Kernel.Host.Attr

/-!
# Kernels compiled by a package with `-ffp-contract=fast`: contraction across statements, which clang does not let a pragma turn off

This module is in the library `MisconfiguredContract` (`lakefile.lean`), compiled with `-ffp-contract=fast` added to the flags. The kernels are
those of `Misconfigured/FastMath.lean`. NumLean prints its pragmas of clang at the start of every body
(`float_control(precise, on)`, `fp contract(off)`, `fp reassociate(off)`, NumLean `97be27ec`); these flags test what
they cover.
-/

namespace MisconfiguredContract

open NumLean NumLean.KernelLang

/-- `x * y + x`: contraction into a fused multiply-add. -/
@[kernel_extern] def mulAdd : ElemKernel .real := kernel% [x, y] => return x[gid] * y[gid] + x[gid]

/-- `(x + y) - y`: reassociation folds it to `x`. -/
@[kernel_extern] def addSub : ElemKernel .real := kernel% [x, y] => return (x[gid] + y[gid]) - y[gid]

/-- `x != x` is true for a NaN; with "no NaNs" the compiler may fold it to false. -/
@[kernel_extern] def isNaN : ElemKernel .real := kernel% [x, y] => return select(x[gid] != x[gid], 1.0, 0.0)

/-- `x + 0.0` is `+0` for `x = -0`; with "no signed zeros" the compiler may fold it to `x`. -/
@[kernel_extern] def addZero : ElemKernel .real := kernel% [x, y] => return x[gid] + 0.0

/-- A sum along a loop: reassociation lets the compiler vectorise it, in another order. -/
@[kernel_extern] def sumLoop : ElemKernel .real := kernel% (m : int) [x, y] =>
  let mut acc : real := 0
  for k in [0:m] do
    acc := acc + x[k] * y[k]
  return acc

/-- `max(x, y)`: the test for a NaN in its text (`b != b`) is folded away when the compiler assumes no NaNs. -/
@[kernel_extern] def maxK : ElemKernel .real := kernel% [x, y] => return max(x[gid], y[gid])

/-- `x * 1e300 - x * 1e300`: `inf - inf` is a NaN; with "no infinities" the compiler may fold it to `0`. -/
@[kernel_extern] def infSub : ElemKernel .real := kernel% [x, y] => return x[gid] * 1e300 - x[gid] * 1e300

end MisconfiguredContract
