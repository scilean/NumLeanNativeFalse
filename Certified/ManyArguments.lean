import NumLeanNativeFalse

/-!
# `False`, from a kernel with more than 64 arguments

`RunCL32.manyParams` copies `x` and has 62 `int` parameters. NumLeanOpenCL refuses a launch with more than 64
arguments, says so on `stderr`, and returns the output buffer as it was allocated; `Kernel.run` goes on with it.
Target `KernelLang.runCL32`; the theorem refuted is `KernelOps.run_eq`. No floating-point operation is involved, and
no device can pass.

Building this module runs the launch, so it needs an OpenCL device **when it is compiled**:
`lake build Certified.ManyArguments`. The proof uses no `sorry`; besides `propext`, `Classical.choice` and `Quot.sound` it depends
on the one axiom that its `native_decide` adds (`#print axioms` below).
-/

namespace Certified

open KernelLang NumLean NumLeanNativeFalse

/-- What is observed of a device tensor: the bits of its entries. -/
def obsMany {n : Nat} (x : (CL Float32)^[n]) : List UInt32 :=
  ((Tensor.toHost x : Float32^[n]).data.toArray.map (·.toBits)).toList

def xMany : (CL Float32)^[4] := Tensor.ofHost (Tensor.ofFn fun i => Float32.ofNat (i.val + 1) : Float32^[4])

def zeros62 : Env (CL Float32) RunCL32.manyParams.sig.params := ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ()))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem manyParams_run_ne :
    obsMany (RunCL32.manyParams.run zeros62 (↑xMany, ()) (Fin 4))
      ≠ obsMany (RunCL32.manyParams.evalTensor (Fin 4) zeros62 (↑xMany, ())) := by
  native_decide

theorem false_of_manyArguments : False := manyParams_run_ne rfl

#print axioms false_of_manyArguments

end Certified
