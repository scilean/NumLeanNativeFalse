import NumLeanNativeFalse
import NumLeanNativeFalse.Device

/-!
# Every test, and the inventory of what is trusted

`all` is the list the runner works through (`Main.lean`).
-/

namespace NumLeanNativeFalse

def all : List Test := hostTests ++ deviceTests

set_option maxRecDepth 20000 in
/-- What Lean's attributes show as trusted in NumLean and NumLeanOpenCL. -/
def inventory : Array Trusted := inventory% NumLean NumLeanOpenCL

end NumLeanNativeFalse
