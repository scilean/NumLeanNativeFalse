import NumLeanNativeFalse.Util
import NumLeanNativeFalse.Storage
import NumLeanNativeFalse.Host.Forged
import NumLeanNativeFalse.Host.Printed
import NumLeanNativeFalse.Host.Config
import NumLeanNativeFalse.Host.Integers
import NumLeanNativeFalse.Host.Fuzz
import NumLeanNativeFalse.Host.Tuning
import NumLeanNativeFalse.Host.Hazards
import NumLeanNativeFalse.Host.LibOps
import NumLeanNativeFalse.Host.Maps
import NumLeanNativeFalse.Host.InPlace
import NumLeanNativeFalse.Host.WorkGroups
import NumLeanNativeFalse.Host.Powers
import NumLeanNativeFalse.Host.Jit
import NumLeanNativeFalse.Host.Generic
import NumLeanNativeFalse.Host.Trusted

/-!
# NumLeanNativeFalse: the tests of the host

One module per gap or group of gaps: `Host/` for the kernels that a launch compiles to C,
`Storage` for NumLean's bytes and machine words. The tests of NumLeanOpenCL are in `NumLeanNativeFalse.Device`, a
library of their own (`lakefile.lean`); the list of all tests is in `NumLeanNativeFalse.All`.
-/

namespace NumLeanNativeFalse

def hostTests : List Test :=
  Printed.tests ++ CertRoute.tests ++ LibOps.tests ++ Integers.tests ++ Fuzz.tests ++ Config.tests ++ Forged.tests ++
    Storage.tests ++ Tuning.tests ++ Alias.tests ++ Maps.tests ++ InPlace.tests ++ WorkGroups.tests ++ Powers.tests ++ JitTests.tests ++ Generic.tests ++ Trusted.tests

/-- Tests that other tests run in processes of their own (`--child`), not in the list. -/
def hidden : List Test := Tuning.hidden ++ Maps.hidden ++ Powers.hidden ++ JitTests.hidden ++ Generic.hidden ++ Trusted.hidden

end NumLeanNativeFalse
