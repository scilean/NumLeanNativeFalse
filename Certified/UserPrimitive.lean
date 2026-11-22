import NumLeanNativeFalse

/-!
# `False`, from a primitive of the kernel language made by a user

`Printed.fakeOne` is a `FnSpec` (a public structure) whose meaning is `1` and whose C text is `0`. The code
generator prints the text verbatim (`Codegen.primC`), and NumLean lists "the text of every primitive, which must
compute its spec" as trusted. The kernel `Printed.callFake` returns the primitive; its compiled launch gives `0`,
its semantics `1`. No floating-point arithmetic beyond the constants, so every machine gives this proof.
-/

namespace Certified

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse NumLeanNativeFalse.Printed

def xs1 : Tensor Float32 (Fin 4) := Tensor.ofFn fun _ => 0
def zs1 : Tensor Float32 (Fin 4) := Tensor.ofFn fun _ => 0

theorem userPrimitive_ne :
    (callFake.host32.val.runAt () (AnyBuf.ofTensor xs1, ()) [4] 0 zs1)[(0 : Fin 4)].toBits ≠
      (callFake.host32.val.k.evalTensorAt () (AnyBuf.ofTensor xs1, ()) [4] 0 zs1)[(0 : Fin 4)].toBits := by
  native_decide

theorem false_of_userPrimitive : False :=
  userPrimitive_ne (congrArg (fun (t : Tensor Float32 (Fin 4)) => t[(0 : Fin 4)].toBits)
    (Host.Compiled.Lemmas.runAt_eq _ _ _ _ _ _))

#print axioms false_of_userPrimitive

end Certified
