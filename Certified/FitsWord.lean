import NumLeanNativeFalse

/-!
# `False`, from a storage that is not in memory

`fitsWord ks` is logically `ArrayType.size ks < USize.size / 2` and at run time the constant `true`: a storage
that exists in memory is smaller. `ArrayType` is an open class, and `Storage.instArrayTypeLazy` is a lawful
instance whose storage is a number `n` standing for `n` units, in no memory. At `n = 2 ^ 64` the compiled
`fitsWord` says `true`, and `lt_usize_size_half_of_fitsWord` turns that into `2 ^ 64 < USize.size / 2`.
-/

namespace Certified

open NumLean NumLeanNativeFalse.Storage

theorem fitsWord_lazy : fitsWord (K := Unit) (2 ^ 64 : Nat) = true := by
  native_decide

theorem false_of_fitsWord : False := by
  have h := lt_usize_size_half_of_fitsWord fitsWord_lazy
  have hs : ArrayType.size (K := Unit) (2 ^ 64 : Nat) = 2 ^ 64 := rfl
  rw [hs] at h
  rcases USize.size_eq with e | e <;> rw [e] at h <;> omega

#print axioms false_of_fitsWord

end Certified
