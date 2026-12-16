import NumLeanNativeFalse.Host.InPlace

/-!
# `False`, from `Tensor.map` that exchanges the parts of complex numbers

`x.map fun z => make (im z) (re z)` is logically that function at every entry (`Tensor.Lemmas.map_eq_ofFn`). From `KernelOps.loopBelow`
entries on it is one launch into the storage of `x`, whose C stores the parts one after the other:
`w0[2 g] = b0[2 g + 1]; w0[2 g + 1] = b0[2 g];` with `w0 = b0`. Here the same storage in a buffer of reals, so that one pair is enough:
`ElemKernel.runFlatInPlace` of the kernel of pairs at `x = (0.25, 0.5)`, with the proof of `Kernel.InPlace` that the library gives.
The compiled launch gives `(0.5, 0.5)`, the semantics `(0.5, 0.25)`.
-/

namespace Certified

open NumLean NumLean.Tensor NumLean.KernelLang NumLeanNativeFalse NumLeanNativeFalse.InPlace

def onePair : Float^[2] := Tensor.ofFn fun i => if i.val = 0 then 0.25 else 0.5

def onePairIns : Ins Float [.real] := (AnyBuf.ofTensor onePair, ())

def bitsOf {n : Nat} (t : Float^[n]) : List UInt64 := (List.finRange n).map fun i => t[i].toBits

theorem inPlaceStore_ne : bitsOf (swapFlat.runFlatInPlace () onePairIns [1] .here (swapFlat_inPlace _ _ _)) ≠
    bitsOf (swapFlat.toKernel.evalTensor () onePairIns [1] onePair) := by native_decide

theorem false_of_inPlaceStore : False :=
  inPlaceStore_ne (congrArg bitsOf (Kernel.Lemmas.runInPlace_eq swapFlat.toKernel () onePairIns [1] .here _ _))

#print axioms false_of_inPlaceStore

end Certified
