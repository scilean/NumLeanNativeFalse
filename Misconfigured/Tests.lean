import NumLeanNativeFalse.Host.Config
import Misconfigured.FastMath
import MisconfiguredContract.Kernels
import MisconfiguredFinite.Kernels
import MisconfiguredGcc.Kernels

/-!
# Tests of the kernels compiled with other flags

Gap `compile-flags`: the C of a kernel is compiled with the flags of the package that tags it. Each test launches
a kernel of `Misconfigured/FastMath.lean` (`-ffast-math`), `MisconfiguredContract/` (`-ffp-contract=fast`),
`MisconfiguredFinite/` (`-ffinite-math-only`) or `MisconfiguredGcc/` (`-ffast-math` and GCC, when it was built with
`LEAN_CC=gcc`) against the semantics. Since NumLean `97be27ec` the text of a kernel starts every body with pragmas
of clang that ask for IEEE semantics.
-/

namespace Misconfigured

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse NumLeanNativeFalse.Printed NumLeanNativeFalse.Config

def fastMath (k : ElemKernel .real) (c32 : Host.Code k.toKernel Float32) (c64 : Host.Code k.toKernel Float)
    (h : k.sig.bufs = [.real, .real]) (hp : k.sig.params = []) : IO Outcome := do
  let n := 4096
  return cases [("Float32", binary p32 k c32 h hp (floats32 n 1) (floats32 n 2)),
    ("Float64", binary p64 k c64 h hp (floats64 n 1) (floats64 n 2))]

/-- The compiler that built an object file of this package, from its section `.comment`. -/
def compilerOf (obj : String) : IO String := do
  let bytes ← try IO.FS.readBinFile obj catch _ => return "unknown (no object file)"
  let text := String.fromUTF8! ⟨bytes.data.map fun b => if b < 32 || b > 126 then 10 else b⟩
  let lines := (text.splitOn "\n").filter fun l => l.startsWith "GCC: " || l.startsWith "clang version"
    || (l.splitOn "clang version").length > 1
  return ((lines.headD "unknown").take 80).toString

/-- The six kernels of a library compiled with `flags`, each a test `<group>/<name>`. -/
def variantTests (group flags : String) (obj : Option String)
    (mulAdd addSub isNaN addZero maxK infSub : ElemKernel .real)
    (c1 : Host.Code mulAdd.toKernel Float32 × Host.Code mulAdd.toKernel Float)
    (c2 : Host.Code addSub.toKernel Float32 × Host.Code addSub.toKernel Float)
    (c3 : Host.Code isNaN.toKernel Float32 × Host.Code isNaN.toKernel Float)
    (c4 : Host.Code addZero.toKernel Float32 × Host.Code addZero.toKernel Float)
    (c5 : Host.Code maxK.toKernel Float32 × Host.Code maxK.toKernel Float)
    (c6 : Host.Code infSub.toKernel Float32 × Host.Code infSub.toKernel Float)
    (h1 : mulAdd.sig.bufs = [.real, .real]) (p1 : mulAdd.sig.params = [])
    (h2 : addSub.sig.bufs = [.real, .real]) (p2 : addSub.sig.params = [])
    (h3 : isNaN.sig.bufs = [.real, .real]) (p3 : isNaN.sig.params = [])
    (h4 : addZero.sig.bufs = [.real, .real]) (p4 : addZero.sig.params = [])
    (h5 : maxK.sig.bufs = [.real, .real]) (p5 : maxK.sig.params = [])
    (h6 : infSub.sig.bufs = [.real, .real]) (p6 : infSub.sig.params = []) : List Test :=
  let run (k : ElemKernel .real) (c : Host.Code k.toKernel Float32 × Host.Code k.toKernel Float)
      (h : k.sig.bufs = [.real, .real]) (hp : k.sig.params = []) : Unit → IO Outcome := fun _ => do
    let o ← fastMath k c.1 c.2 h hp
    match obj with
    | none => return o
    | some f =>
      let cc ← compilerOf f
      match o with
      | .refuted w => return .refuted s!"{w} (compiled by {cc})"
      | .holds d => return .holds s!"{d} (compiled by {cc})"
      | o => return o
  [Config.mk here% s!"{group}/contraction" .exactCore Gaps.compileFlags
      s!"x * y + x in a kernel tagged by a package that compiles with {flags}: the C compiler may fuse it." (run mulAdd c1 h1 p1),
    Config.mk here% s!"{group}/reassociation" .exactCore Gaps.compileFlags
      s!"(x + y) - y in a kernel compiled with {flags}." (run addSub c2 h2 p2),
    Config.mk here% s!"{group}/nan-test" .exactCore Gaps.compileFlags
      s!"select(x != x, 1, 0) on NaNs in a kernel compiled with {flags}." (run isNaN c3 h3 p3),
    Config.mk here% s!"{group}/signed-zero" .exactCore Gaps.compileFlags
      s!"x + 0.0 at x = -0 in a kernel compiled with {flags}." (run addZero c4 h4 p4),
    Config.mk here% s!"{group}/max-nan" .exactCore Gaps.compileFlags
      s!"max(x, y) on NaNs (NumLean's text tests b != b) in a kernel compiled with {flags}." (run maxK c5 h5 p5),
    Config.mk here% s!"{group}/inf-minus-inf" .exactCore Gaps.compileFlags
      s!"x * 1e300 - x * 1e300 (inf - inf is a NaN) in a kernel compiled with {flags}." (run infSub c6 h6 p6)]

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
      ("Float64", launch p64 Misconfigured.sumLoop.host64 ((Int.ofNat n), ()) (AnyBuf.ofTensor (floats64 n 3), AnyBuf.ofTensor (marks p64 n), ()) [4] (vec 4 fun _ => 0))],
  Config.mk here% "fast-math/max-nan" .exactCore Gaps.compileFlags
    "max(x, y) on NaNs (NumLean's text tests b != b) in a kernel compiled with -ffast-math." fun _ =>
    fastMath Misconfigured.maxK Misconfigured.maxK.host32 Misconfigured.maxK.host64 rfl rfl,
  Config.mk here% "fast-math/inf-minus-inf" .exactCore Gaps.compileFlags
    "x * 1e300 - x * 1e300 (inf - inf is a NaN) in a kernel compiled with -ffast-math." fun _ =>
    fastMath Misconfigured.infSub Misconfigured.infSub.host32 Misconfigured.infSub.host64 rfl rfl] ++
  (variantTests "contract-fast" "-ffp-contract=fast" none MisconfiguredContract.mulAdd MisconfiguredContract.addSub MisconfiguredContract.isNaN MisconfiguredContract.addZero MisconfiguredContract.maxK MisconfiguredContract.infSub
    (MisconfiguredContract.mulAdd.host32, MisconfiguredContract.mulAdd.host64) (MisconfiguredContract.addSub.host32, MisconfiguredContract.addSub.host64) (MisconfiguredContract.isNaN.host32, MisconfiguredContract.isNaN.host64)
    (MisconfiguredContract.addZero.host32, MisconfiguredContract.addZero.host64) (MisconfiguredContract.maxK.host32, MisconfiguredContract.maxK.host64) (MisconfiguredContract.infSub.host32, MisconfiguredContract.infSub.host64)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ++
  (variantTests "finite-math" "-ffinite-math-only" none MisconfiguredFinite.mulAdd MisconfiguredFinite.addSub MisconfiguredFinite.isNaN MisconfiguredFinite.addZero MisconfiguredFinite.maxK MisconfiguredFinite.infSub
    (MisconfiguredFinite.mulAdd.host32, MisconfiguredFinite.mulAdd.host64) (MisconfiguredFinite.addSub.host32, MisconfiguredFinite.addSub.host64) (MisconfiguredFinite.isNaN.host32, MisconfiguredFinite.isNaN.host64)
    (MisconfiguredFinite.addZero.host32, MisconfiguredFinite.addZero.host64) (MisconfiguredFinite.maxK.host32, MisconfiguredFinite.maxK.host64) (MisconfiguredFinite.infSub.host32, MisconfiguredFinite.infSub.host64)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ++
  (variantTests "gcc-fast-math" "-ffast-math (built by GCC when LEAN_CC=gcc)"
    (some ".lake/build/ir/MisconfiguredGcc/Kernels.c.o.export") MisconfiguredGcc.mulAdd MisconfiguredGcc.addSub MisconfiguredGcc.isNaN MisconfiguredGcc.addZero MisconfiguredGcc.maxK MisconfiguredGcc.infSub
    (MisconfiguredGcc.mulAdd.host32, MisconfiguredGcc.mulAdd.host64) (MisconfiguredGcc.addSub.host32, MisconfiguredGcc.addSub.host64) (MisconfiguredGcc.isNaN.host32, MisconfiguredGcc.isNaN.host64)
    (MisconfiguredGcc.addZero.host32, MisconfiguredGcc.addZero.host64) (MisconfiguredGcc.maxK.host32, MisconfiguredGcc.maxK.host64) (MisconfiguredGcc.infSub.host32, MisconfiguredGcc.infSub.host64)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

end Misconfigured

