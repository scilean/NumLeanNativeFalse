import NumLeanNativeFalse

/-!
# `False`, from the bytes of a NaN

`Bytes.writeFloat` is logically the little-endian bytes of `x.toBits`, and core's `Float.toBits` gives one NaN
(`0x7ff8000000000000`) for every NaN. Its compiled body is a `memcpy` of the double, which keeps the sign and the
payload. A NaN with the sign bit set (core's NaN, negated) written and read back by `Bytes.readUInt64` has the
sign bit at run time and not in the logic. The sign of a negated NaN is IEEE 754 on every CPU.
-/

namespace Certified

open NumLean NumLeanNativeFalse.Storage

theorem nanBytes_ne : compiledBytes64 (negNaN64 ()) ≠ specBytes64 (negNaN64 ()) := by
  native_decide

/-- Logically the two are one: `writeFloat` and `readUInt64` are their logical bodies. -/
theorem compiledBytes64_eq (x : Float) : compiledBytes64 x = specBytes64 x := rfl

theorem false_of_nanBytes : False := nanBytes_ne (compiledBytes64_eq _)

#print axioms false_of_nanBytes

end Certified
