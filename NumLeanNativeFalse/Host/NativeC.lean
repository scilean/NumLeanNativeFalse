import NumLeanNativeFalse.Storage

/-!
# A constant that is `0` for the logic and `1` for compiled code

`nativeC` reads `fitsWord` of the lazy storage of `2 ^ 64` units (`Storage.lean`), which is false for the logic
(`nativeC_eq`) and the constant `true` at run time (NumLean's documented belief, `storage-in-memory`). The kernels
of `Host/Hazards.lean` reach it by every route that the attribute `@[kernel_extern]` of NumLean rc2 might not have followed.
-/

namespace NumLeanNativeFalse.CertRoute

open NumLean NumLeanNativeFalse.Storage

/-- `0` for the logic, `1` for compiled code (`fitsWord` is the constant `true` at run time). -/
def nativeC : Int := if fitsWord (K := Unit) (2 ^ 64 : Nat) then 1 else 0

/-- `nativeC` is `0`: the lazy storage of `2^64` units does not fit a machine word. -/
theorem nativeC_eq : nativeC = 0 := by
  unfold nativeC
  split
  · next h =>
    have h := lt_usize_size_half_of_fitsWord h
    have hs : ArrayType.size (K := Unit) (2 ^ 64 : Nat) = 2 ^ 64 := rfl
    rw [hs] at h
    rcases USize.size_eq with e | e <;> rw [e] at h <;> omega
  · rfl

end NumLeanNativeFalse.CertRoute
