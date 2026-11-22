import NumLeanNativeFalse

/-!
# `False`, from a buffer of integers whose elements and storage disagree

`Forged.forgedInts` is `AnyBuf.ints` with the elements `fun _ => 1` and a storage of four zeros: the constructor
relates the two by nothing, and every proof it asks for is about the elements. The semantics reads the elements,
the compiled C of `Kernels.readInts` the storage. No floating-point arithmetic beyond the conversion of `0` and
`1`, so every machine gives this proof.
-/

namespace Certified

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse NumLeanNativeFalse.Forged NumLeanNativeFalse.Kernels

def zs4 : Tensor Float32 (Fin 4) := Tensor.ofFn fun _ => 0

theorem forgedInts_ne :
    (readInts.host32.val.runAt () (forgedInts Float32, ()) [4] 0 zs4)[(0 : Fin 4)].toBits ≠
      (readInts.host32.val.k.evalTensorAt () (forgedInts Float32, ()) [4] 0 zs4)[(0 : Fin 4)].toBits := by
  native_decide

theorem false_of_forgedIntBuffer : False :=
  forgedInts_ne (congrArg (fun (t : Tensor Float32 (Fin 4)) => t[(0 : Fin 4)].toBits) (Host.Compiled.Lemmas.runAt_eq _ _ _ _ _ _))

#print axioms false_of_forgedIntBuffer

end Certified
