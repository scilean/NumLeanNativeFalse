import NumLeanNativeFalse.Util
import NumLeanNativeFalse.Host.Forged
import NumLeanNativeFalse.Storage
import NumLeanNativeFalse.Device.Launch
import NumLeanNativeFalse.Device.Scalar
import NumLeanNativeFalse.Host.Printed
import NumLeanNativeFalse.Host.Config
import NumLeanNativeFalse.Host.Integers
import NumLeanNativeFalse.Host.Fuzz

/-!
# NumLeanNativeFalse: every test

One module per gap or group of gaps: `Host/` for the kernels that `@[kernel_extern]` compiles to C, `Storage` for
NumLean's bytes and machine words, `Device/` for NumLeanOpenCL (kernels and scalars on an OpenCL device). `all` is the list the runner works through.
-/

namespace NumLeanNativeFalse

/-- A test that needs an OpenCL device. -/
def Test.onDevice (t : Test) : Bool := t.name.startsWith "device/" || t.name.startsWith "CLFloat32/"

def all : List Test :=
  Printed.tests ++ Integers.tests ++ Fuzz.tests ++ Config.tests ++ Forged.tests ++ Storage.tests ++
    DevicePrinted.tests ++ DeviceLaunch.tests ++ DeviceScalar.tests

/-- What Lean's attributes show as trusted in NumLean and NumLeanOpenCL. -/
def inventory : Array Trusted := inventory% NumLean NumLeanOpenCL

end NumLeanNativeFalse
