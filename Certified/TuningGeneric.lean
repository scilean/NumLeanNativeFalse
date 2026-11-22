import NumLeanNativeFalse

/-!
# One half of `False` from the tuning tables: the generic loop

**Build it with the tuning file that sends every call to NumLean's generic loops**:

```
NUMLEAN_TUNING_HOST=$PWD/tuning/generic.txt lake build Certified.TuningGeneric
```

`Tuning.dotBits64 ()` is the bits of one call of the instance `TensorRingOps (Buffer Float64) Float64`: a dot
product of 1000 entries. The instance is a dispatch on `Host.Tuning.current`, one opaque constant for the logic,
which the interpreter of Lean reads from the environment when it loads NumLean. Under this setting the call runs the
generic loop. `Certified.TuningKernel`, built under the other setting, proves another value of the same term, and
`Certified.TuningFalse` puts the two together.
-/

namespace Certified

open NumLeanNativeFalse.Tuning

theorem dot_under_generic : dotBits64 () = 0xc05b9129268518ac := by native_decide

end Certified
