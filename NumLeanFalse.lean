import NumLeanFalse.Util
import NumLeanFalse.Gen
import NumLeanFalse.Kernel.RunCL32
import NumLeanFalse.Kernel.RunW32
import NumLeanFalse.Kernel.RunS32
import NumLeanFalse.OpenCL.Scalar32

/-!
# NumLeanFalse: every test, grouped by the declaration it targets

One module per target under `NumLeanFalse/`. `all seed fuzz` is the list the runner works through: `fuzz` random
kernels per fuzzer, from the seed `seed`.
-/

namespace NumLeanFalse

def all (seed fuzz : Nat) : List Test :=
  RunCL32.tests seed fuzz ++ RunS32.tests seed fuzz ++ RunW32.tests ++ Scalar32.tests

/-- What Lean's attributes show as trusted in the libraries under test. -/
def inventory : Array Trusted := inventory% NumLean NumLeanOpenCL NumLeanKernel NumLeanKernelOpenCL

end NumLeanFalse
