import NumLeanNativeFalse.Device.Launch
import NumLeanNativeFalse.Device.Scalar
import NumLeanNativeFalse.Device.LibOps
import NumLeanNativeFalse.Device.Port
import NumLeanNativeFalse.Device.Powers

/-!
# The tests of NumLeanOpenCL: kernels and scalars on an OpenCL device
-/

namespace NumLeanNativeFalse

/-- A test that needs an OpenCL device. -/
def Test.onDevice (t : Test) : Bool := t.name.startsWith "device/" || t.name.startsWith "CLFloat32/" || t.name.startsWith "CLComplex32/"

def deviceHidden : List Test := DevicePrinted.hidden ++ DeviceLibOps.hidden ++ DeviceScalar.hidden ++ DevicePowers.hidden ++ DevicePort.hidden

def deviceTests : List Test :=
  DevicePrinted.tests ++ DeviceLaunch.tests ++ DeviceLibOps.tests ++ DeviceScalar.tests ++ DevicePort.tests ++ DevicePowers.tests

end NumLeanNativeFalse
