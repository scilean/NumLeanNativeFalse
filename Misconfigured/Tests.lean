import NumLeanNativeFalse.Host.Config
import Misconfigured.FastMath

/-!
# Tests of the kernels compiled with `-ffast-math`

Gap `compile-flags`: the C of a kernel is compiled with the flags of the package that tags it. Each test launches
a kernel of `Misconfigured/FastMath.lean` against the semantics.
-/

namespace Misconfigured

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse NumLeanNativeFalse.Printed NumLeanNativeFalse.Config

def fastMath (k : ElemKernel .real) (c32 : Host.Code k.toKernel Float32) (c64 : Host.Code k.toKernel Float)
    (h : k.sig.bufs = [.real, .real]) (hp : k.sig.params = []) : IO Outcome := do
  let n := 4096
  return cases [("Float32", binary p32 k c32 h hp (floats32 n 1) (floats32 n 2)),
    ("Float64", binary p64 k c64 h hp (floats64 n 1) (floats64 n 2))]

def tests : List Test := [
  Config.mk here% "fast-math/contraction" .exactCore Gaps.compileFlags
    "x * y + x in a kernel tagged by a package that adds -ffast-math: the C compiler may fuse it." fun _ =>
    fastMath Misconfigured.mulAdd Misconfigured.mulAdd.host32 Misconfigured.mulAdd.host64 rfl rfl,
  Config.mk here% "fast-math/reassociation" .exactCore Gaps.compileFlags
    "(x + y) - y in a kernel compiled with -ffast-math: reassociation folds it to x." fun _ =>
    fastMath Misconfigured.addSub Misconfigured.addSub.host32 Misconfigured.addSub.host64 rfl rfl,
  Config.mk here% "fast-math/nan-test" .exactCore Gaps.compileFlags
    "select(x != x, 1, 0) on NaNs in a kernel compiled with -ffast-math, which assumes there are no NaNs." fun _ =>
    fastMath Misconfigured.isNaN Misconfigured.isNaN.host32 Misconfigured.isNaN.host64 rfl rfl,
  Config.mk here% "fast-math/signed-zero" .exactCore Gaps.compileFlags
    "x + 0.0 at x = -0 in a kernel compiled with -ffast-math, which assumes zeros have no sign." fun _ =>
    fastMath Misconfigured.addZero Misconfigured.addZero.host32 Misconfigured.addZero.host64 rfl rfl,
  Config.mk here% "fast-math/sum-loop" .exactCore Gaps.compileFlags
    "A dot product along a loop in a kernel compiled with -ffast-math: the compiler may vectorise it in another \
    order." fun _ => do
    let n : Nat := 1000
    return cases [
      ("Float32", launch p32 Misconfigured.sumLoop.host32 ((Int.ofNat n), ()) (AnyBuf.ofTensor (floats32 n 3), AnyBuf.ofTensor (marks p32 n), ()) [4] (vec 4 fun _ => 0)),
      ("Float64", launch p64 Misconfigured.sumLoop.host64 ((Int.ofNat n), ()) (AnyBuf.ofTensor (floats64 n 3), AnyBuf.ofTensor (marks p64 n), ()) [4] (vec 4 fun _ => 0))]]

end Misconfigured
