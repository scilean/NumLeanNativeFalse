import NumLeanNativeFalse

/-!
# `False`, from an element size that is not the size

`ByteRepr` has a field `nUSize`, the element size that the compiled reads of `Buffer` multiply by; its docstring
says it is data with no law and that instances keep the default. `Storage.instByteReprB` copies the lawful fields
of `UInt8` and sets `nUSize := 0`. The buffer of the bytes `1, 2` has `2` at index `1` logically; the compiled
`getD` tests the index against the byte size divided by `0`, and gives the default `0`.
-/

namespace Certified

open NumLean NumLeanNativeFalse.Storage

theorem getD_ne : (twoBytes.getD 1 ⟨0⟩).v ≠ 2 := by
  native_decide

theorem getD_eq : (twoBytes.getD 1 ⟨0⟩).v = 2 := by
  decide +kernel

theorem false_of_elementSize : False := getD_ne getD_eq

#print axioms false_of_elementSize

end Certified
