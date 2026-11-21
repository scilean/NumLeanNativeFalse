import NumLeanNativeFalse.Util
import NumLeanNativeFalse.Gen
import NumLeanNativeFalse.Kernel.RunCL32
import NumLeanNativeFalse.Kernel.RunW32
import NumLeanNativeFalse.Kernel.RunS32
import NumLeanNativeFalse.OpenCL.Scalar32
import NumLeanNativeFalse.Kernel.Integers
import NumLeanNativeFalse.Kernel.WorkGroupRandom

/-!
# NumLeanNativeFalse: every test, grouped by the declaration it targets

One module per target under `NumLeanNativeFalse/`. `all seed fuzz` is the list the runner works through: `fuzz` random
kernels per fuzzer, from the seed `seed`.
-/

namespace NumLeanNativeFalse

def all (seed fuzz : Nat) : List Test :=
  RunCL32.tests seed fuzz ++ Integers.tests ++ RunS32.tests seed fuzz ++ RunW32.tests ++ WorkGroupRandom.tests seed fuzz ++ Scalar32.tests

/-- What Lean's attributes show as trusted in the libraries under test. -/
def inventory : Array Trusted := inventory% NumLean NumLeanOpenCL NumLeanKernel NumLeanKernelOpenCL

end NumLeanNativeFalse
