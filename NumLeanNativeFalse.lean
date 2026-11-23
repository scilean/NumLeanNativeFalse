import NumLeanNativeFalse.Util
import NumLeanNativeFalse.Host.Forged
import NumLeanNativeFalse.Storage
import NumLeanNativeFalse.Device.Launch
import NumLeanNativeFalse.Device.Scalar
import NumLeanNativeFalse.Device.LibOps
import NumLeanNativeFalse.Device.Port
import NumLeanNativeFalse.Host.Printed
import NumLeanNativeFalse.Host.Config
import NumLeanNativeFalse.Host.Integers
import NumLeanNativeFalse.Host.Fuzz
import NumLeanNativeFalse.Host.Tuning
import NumLeanNativeFalse.Host.Cert
import NumLeanNativeFalse.Host.LibOps
import NumLeanNativeFalse.Host.Maps

/-!
# NumLeanNativeFalse: every test

One module per gap or group of gaps: `Host/` for the kernels that `@[kernel_extern]` compiles to C, `Storage` for
NumLean's bytes and machine words, `Device/` for NumLeanOpenCL (kernels and scalars on an OpenCL device). `all` is the list the runner works through.
-/

namespace NumLeanNativeFalse

/-- A test that needs an OpenCL device. -/
def Test.onDevice (t : Test) : Bool := t.name.startsWith "device/" || t.name.startsWith "CLFloat32/"

def all : List Test :=
  Printed.tests ++ CertRoute.tests ++ LibOps.tests ++ Integers.tests ++ Fuzz.tests ++ Config.tests ++ Forged.tests ++ Storage.tests ++
    Tuning.tests ++ Alias.tests ++ Maps.tests ++ DevicePrinted.tests ++ DeviceLaunch.tests ++ DeviceLibOps.tests ++ DeviceScalar.tests ++ DevicePort.tests

/-- Tests that other tests run in processes of their own (`--child`), not in the list. -/
def hidden : List Test := Tuning.hidden ++ Alias.hidden ++ CertRoute.hidden ++ Maps.hidden

/-- What Lean's attributes show as trusted in NumLean and NumLeanOpenCL. -/
def inventory : Array Trusted := inventory% NumLean NumLeanOpenCL

end NumLeanNativeFalse
