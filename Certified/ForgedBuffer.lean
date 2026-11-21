import NumLeanNativeFalse

/-!
# `False`, from an integer buffer whose elements and storage disagree

`RunCL32.forged` is `AnyBuf.ints` with the elements `fun _ => 1` and a storage of four zeros: the constructor
relates the two by nothing, and every proof it asks for is about the elements. The semantics reads the elements,
the printed kernel the storage. Target `KernelLang.runCL32`; the theorem refuted is `KernelOps.run_eq`. No
floating-point operation is involved, and no device can pass.

Building this module runs the launch, so it needs an OpenCL device **when it is compiled**:
`lake build Certified.ForgedBuffer`. The proof uses no `sorry`; besides `propext`, `Classical.choice` and `Quot.sound` it depends
on the one axiom that its `native_decide` adds (`#print axioms` below).
-/

namespace Certified

open KernelLang NumLean NumLeanNativeFalse

/-- What is observed of a device tensor: the bits of its entries. -/
def obsForged {n : Nat} (x : (CL Float32)^[n]) : List UInt32 :=
  ((Tensor.toHost x : Float32^[n]).data.toArray.map (·.toBits)).toList

def xForged : (CL Float32)^[4] := Tensor.ofHost (Tensor.ofFn fun i => Float32.ofNat (i.val + 1) : Float32^[4])

theorem forged_run_ne :
    obsForged (RunCL32.gatherK.run () (RunCL32.forged (CL Float32), ↑xForged, ()) (Fin 4))
      ≠ obsForged (RunCL32.gatherK.evalTensor (Fin 4) () (RunCL32.forged (CL Float32), ↑xForged, ())) := by
  native_decide

theorem false_of_forgedBuffer : False := forged_run_ne rfl

#print axioms false_of_forgedBuffer

end Certified
