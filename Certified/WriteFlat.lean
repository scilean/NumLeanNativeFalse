import NumLeanNativeFalse

/-!
# `False`, from a block written past its function

`HasFlatRepr.writeFlat g ks off j` writes `g 0, …, g (j - 1)` at `off, …` and logically skips a position `i` with
`i ≥ n` (`g : Fin n → K`). Its compiled body has no such test: it calls `g` at a `Fin n` whose value is `n` and
stores the result. With `g : Fin 1 → Float` and `j = 2` the entry `1` of `#[0, 0, 0]` changes at run time and not
in the logic.
-/

namespace Certified

open NumLean NumLeanNativeFalse.Storage

def ks : Array Float := #[0, 0, 0]

theorem writeFlat_ne : (HasFlatRepr.writeFlat g1 ks 0 2)[1]!.toBits ≠ ks[1]!.toBits := by
  native_decide

theorem writeFlat_eq : (HasFlatRepr.writeFlat g1 ks 0 2)[1]! = ks[1]! := by
  simp [HasFlatRepr.writeFlat, ks, ArrayType.set, ArrayType.size]

theorem false_of_writeFlat : False := writeFlat_ne (congrArg Float.toBits writeFlat_eq)

#print axioms false_of_writeFlat

end Certified
