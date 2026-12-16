import NumLeanNativeFalse.Host.InPlace

/-!
# `False`, from a user's `Tensor.map` at `Complex64`

As `Certified.InPlaceStore`, with nothing but the operation that every user calls: the map that exchanges the real and the imaginary part, on
1000 entries. Entry 0 of `x` is `1 + 0.5 i`; the function gives `0.5 + i`, the launch `0.5 + 0.5 i`.
-/

namespace Certified

open NumLean NumLean.Tensor NumLeanNativeFalse.InPlace

def partsOf {n : Nat} (t : Complex64^[n]) : List (UInt64 × UInt64) := (List.finRange n).map fun i => (t[i].re.toBits, t[i].im.toBits)

/-- The same entries by a Lean loop. -/
def swapped {n : Nat} (x : Complex64^[n]) : Complex64^[n] := Tensor.ofFn fun i => RCOps.make (RCOps.im x[i]) (RCOps.re x[i])

theorem swap64_eq {n : Nat} (x : Complex64^[n]) : swap64 x = swapped x :=
  Tensor.Lemmas.map_eq_ofFn _ _ _

theorem inPlaceMap_ne : partsOf (swap64 (small64 1000)) ≠ partsOf (swapped (small64 1000)) := by native_decide

theorem false_of_inPlaceMap : False := inPlaceMap_ne (congrArg partsOf (swap64_eq _))

#print axioms false_of_inPlaceMap

end Certified
