import NumLeanNativeFalse

/-!
# `False`, from a work-group larger than the device has

NumLeanKernel's `sumLanes 11` (work-groups of 2048) with its own proof of independence, on four ones. A device
whose largest work-group is smaller refuses the launch; NumLeanOpenCL says so on `stderr` and returns the zeros the
launch was to store into. Target `KernelLang.runW32`; the theorem refuted is `WKernelOps.run_eq`.

**This proof depends on the device**: it compiles on a device with work-groups of at most 1024 (many GPUs), and
`native_decide` fails on one with larger groups (raise `11`).

Building this module runs the launch, so it needs an OpenCL device **when it is compiled**:
`lake build Certified.WorkGroupSize`. The proof uses no `sorry`; besides `propext`, `Classical.choice` and `Quot.sound` it depends
on the one axiom that its `native_decide` adds (`#print axioms` below).
-/

namespace Certified

open KernelLang NumLean NumLeanNativeFalse

/-- What is observed of a device tensor: the bits of its entries. -/
def obsGroup {n : Nat} (x : (CL Float32)^[n]) : List UInt32 :=
  ((Tensor.toHost x : Float32^[n]).data.toArray.map (·.toBits)).toList

def ones4 : (CL Float32)^[4] := Tensor.ofHost (Tensor.ofFn fun _ => 1 : Float32^[4])
def zero1 : (CL Float32)^[1] := Tensor.ofHost (Tensor.ofFn fun _ => 0 : Float32^[1])

theorem sumLanes_run_ne :
    obsGroup ((sumLanes 11).run ((4 : Int), ((2048 : Int), ())) (AnyBuf.ofTensor ones4, ()) [1] zero1
        (Reduce.Lemmas.sum_independent 11 _ _ _ 1 1))
      ≠ obsGroup ((sumLanes 11).evalTensor ((4 : Int), ((2048 : Int), ())) (AnyBuf.ofTensor ones4, ()) [1] zero1) := by
  native_decide

theorem false_of_workGroupSize : False := sumLanes_run_ne rfl

#print axioms false_of_workGroupSize

end Certified
