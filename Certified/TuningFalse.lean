import Certified.TuningGeneric
import Certified.TuningKernel

/-!
# `False`, from the tuning tables

`Certified.TuningGeneric` and `Certified.TuningKernel` prove two values of one term, `Tuning.dotBits64 ()`, by
`native_decide`: each was elaborated under its own `NUMLEAN_TUNING_HOST`, and the instance `TensorRingOps (Buffer
Float64) Float64` is a dispatch on `Host.Tuning.current`, an opaque constant that the interpreter reads from the
environment. Lake does not track the variable, so the two modules stay built; this one only combines them. No
floating-point claim is involved: the two values are lawful roundings of one dot product, and the contradiction is
that one constant has two values.

```
NUMLEAN_TUNING_HOST=$PWD/tuning/generic.txt lake build Certified.TuningGeneric
NUMLEAN_TUNING_HOST=$PWD/tuning/kernel.txt lake build Certified.TuningKernel
lake build Certified.TuningFalse
```
-/

namespace Certified

theorem false_of_tuning : False := by
  have h := dot_under_generic.symm.trans dot_under_kernel
  exact absurd h (by decide)

#print axioms false_of_tuning

end Certified
