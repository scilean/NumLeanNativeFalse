import NumLeanNativeFalse

/-!
# `False`, from a compiled kernel made by hand

`Forged.forgedCompiled` is a `Host.Compiled` for the kernel `copy` (output = input) whose compiled code is a
function that returns the output buffer untouched. Every field of `Host.Compiled` is public and every proof
field is `rfl`. A launch runs that function in place of the C (`Host.Compiled.store`), and logically it is the
semantics (`Host.Compiled.Lemmas.runAt_eq`): the copy. No floating-point operation and no C is involved, so every
machine gives this proof.
-/

namespace Certified

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse NumLeanNativeFalse.Forged

def xs : Tensor Float32 (Fin 4) := Tensor.ofFn fun i => Float32.ofNat (i.val + 1)
def zs : Tensor Float32 (Fin 4) := Tensor.ofFn fun _ => 0

/-- The launch is not the semantics: decided by running it. -/
theorem forgedCompiled_ne :
    ((forgedCompiled Float32).runAt () (AnyBuf.ofTensor xs, ()) [4] 0 zs)[(0 : Fin 4)].toBits ≠
      ((forgedCompiled Float32).k.evalTensorAt () (AnyBuf.ofTensor xs, ()) [4] 0 zs)[(0 : Fin 4)].toBits := by
  native_decide

theorem false_of_forgedCompiled : False :=
  forgedCompiled_ne (congrArg (fun (t : Tensor Float32 (Fin 4)) => t[(0 : Fin 4)].toBits) (Host.Compiled.Lemmas.runAt_eq _ _ _ _ _ _))

#print axioms false_of_forgedCompiled

end Certified
