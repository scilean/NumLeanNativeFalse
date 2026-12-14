import NumLeanNativeFalse.Host.Powers

/-!
# `False`, from the compiled kernel `cos(0.85)`

A package with NumLean's own flags. The C of `cosLitK` at `Float32` has `__builtin_cosf(0x1.b33334p-1f)`; clang folds it when
it builds the module: the `cos` of double precision, rounded, `0x1.51e94ep-1`. The semantics is `Float32.cos`, the
`cosf` of the C library: `0x1.51e95p-1` with glibc 2.39. (`Codegen.elemArg` puts such an operand behind `opaque`, which on
the host prints the operand itself.)
-/

namespace Certified

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse NumLeanNativeFalse.Powers

def ones : Tensor Float32 (Fin 4) := Tensor.ofFn fun _ => 1

def cosLaunched : Tensor Float32 (Fin 4) :=
  cosLitK.host32.runAt () (AnyBuf.ofTensor ones, AnyBuf.ofTensor ones, ()) [4] 0 ones

def cosMeant : Tensor Float32 (Fin 4) :=
  cosLitK.toKernel.evalTensorAt () (AnyBuf.ofTensor ones, AnyBuf.ofTensor ones, ()) [4] 0 ones

theorem literalKernel_ne : cosLaunched[(0 : Fin 4)].toBits ≠ cosMeant[(0 : Fin 4)].toBits := by native_decide

theorem false_of_literalKernel : False :=
  literalKernel_ne (congrArg (fun t : Tensor Float32 (Fin 4) => t[(0 : Fin 4)].toBits) (Host.Code.Lemmas.runAt_eq _ _ _ _ _ _))

#print axioms false_of_literalKernel

end Certified
