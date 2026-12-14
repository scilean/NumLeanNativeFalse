import NumLeanNativeFalse.Host.Powers

/-!
# `False`, from `Float32.cos 0.85`

No kernel and no tensor. NumLean compiles a float literal to C that clang evaluates when it builds the module
(`FastLiterals.float32OfScientificFast`, an inline `extern`), so clang sees `cosf(0.85f)` and folds it: the `cos` of double
precision, rounded. The same function at an argument known at run time calls the `cosf` of the C library, whose last
bit is another. In Lean without NumLean the literal is a call of the runtime, which clang does not fold.
-/

namespace Certified

open NumLeanNativeFalse.Powers

theorem literalScalar_ne : ((scalarLits ()).headD 0).toBits ≠ ((scalarAt 0.85 0.68 6.2 0.9999999 0.05).headD 0).toBits := by
  native_decide

theorem false_of_literalScalar : False := literalScalar_ne (by rw [scalarLits_eq])

#print axioms false_of_literalScalar

end Certified
