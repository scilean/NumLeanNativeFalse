import NumLeanNativeFalse

/-!
# One half of `False` from the tuning tables: the compiled kernel

**Build it with the tuning file that sends every call to NumLean's compiled kernels**:

```
NUMLEAN_TUNING_HOST=$PWD/tuning/kernel.txt lake build Certified.TuningKernel
```

`Tuning.dotBits64 ()` is the bits of one call of the instance `TensorRingOps (Buffer Float64) Float64`: a dot
product of 1000 entries. The instance is a dispatch on `Host.Tuning.current`, one opaque constant for the logic,
which the interpreter of Lean reads from the environment when it loads NumLean. Under this setting the call runs the
compiled kernel. `Certified.TuningGeneric`, built under the other setting, proves another value of the same term, and
`Certified.TuningFalse` puts the two together.
-/

namespace Certified

open NumLeanNativeFalse.Tuning

theorem dot_under_kernel : dotBits64 () = 0xc05b9129268518b0 := by native_decide

end Certified
