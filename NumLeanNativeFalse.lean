import NumLeanNativeFalse.Util
import NumLeanNativeFalse.Host.Forged
import NumLeanNativeFalse.Storage
import NumLeanNativeFalse.Host.Printed
import NumLeanNativeFalse.Host.Config
import NumLeanNativeFalse.Host.Integers
import NumLeanNativeFalse.Host.Fuzz

/-!
# NumLeanNativeFalse: every test

One module per gap or group of gaps: `Host/` for the kernels that `@[kernel_extern]` compiles to C, `Storage` for
NumLean's bytes and machine words. `all` is the list the runner works through.
-/

namespace NumLeanNativeFalse

def all : List Test :=
  Printed.tests ++ Integers.tests ++ Fuzz.tests ++ Config.tests ++ Forged.tests ++ Storage.tests

/-- What Lean's attributes show as trusted in NumLean. -/
def inventory : Array Trusted := inventory% NumLean

end NumLeanNativeFalse
