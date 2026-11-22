import NumLeanNativeFalse.Host.Printed
import NumLeanNativeFalse.Storage

/-!
# The attribute's own certificate, for a kernel the elaborator computes otherwise than the logic

`@[kernel_extern]` declares `B.kernel := X` (the term), prints the C of the kernel **as the interpreter of Lean
computes it** (`evalAs (Kernel.toHostC X …)`), and declares the certificate `B.cert<p> : Unit → Host.Cert B.kernel …`
for the calls of that C (gap `compiled-provenance`). The interpreter calls the compiled code of the libraries it
loads, so where a definition's compiled code is not its logical body (a documented belief of NumLean: `fitsWord`,
the bytes of a NaN), the C is printed from another kernel than the one the certificate names.

`nativeK` is `Printed.staged nativeC`: a kernel with the constant `nativeC`, which is `0` for the logic
(`fitsWord` of the lazy storage of `2^64` units is false, `nativeC_eq`) and `1` for compiled code. The attribute
accepts it; its launch runs the C of the constant `1`, and `Host.Code.Lemmas.runAt_eq` says it computes the kernel of
the constant `0`. `Certified/NativeKernel.lean` proves `False` from it.
-/

namespace NumLeanNativeFalse.CertRoute

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse.Storage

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

/-- **The kernel with the constant `nativeC`**, compiled by the attribute. -/
@[kernel_extern] def nativeK : ElemKernel .real := Printed.staged nativeC

def xs : Tensor Float32 (Fin 3) := Tensor.ofFn fun i => Float32.ofNat (i.val + 1)
def zs : Tensor Float32 (Fin 3) := Tensor.ofFn fun _ => 0

/-- The first output of the kernel of the constant `c`, by the semantics, as bits. -/
def semBits (c : Int) : UInt32 :=
  ((Printed.staged c).toKernel.evalTensorAt ((5 : Int), ()) (AnyBuf.ofTensor xs, ()) [3] 0 zs)[(0 : Fin 3)].toBits

/-- The first output of the launch of `nativeK`, as bits. -/
def launchBits (_ : Unit) : UInt32 :=
  (nativeK.host32.runAt ((5 : Int), ()) (AnyBuf.ofTensor xs, ()) [3] 0 zs)[(0 : Fin 3)].toBits

/-- The launch is the semantics of `nativeK`, which is the kernel of the constant `nativeC`. -/
theorem launchBits_eq : launchBits () = semBits nativeC :=
  congrArg (fun (t : Tensor Float32 (Fin 3)) => t[(0 : Fin 3)].toBits) (Host.Code.Lemmas.runAt_eq _ _ _ _ _ _)

def tests : List Test := [
  { name := "forged/certificate-of-native-kernel", loc := here%, target := target% KernelLang.Host.Compiled.store,
    breaks := some ``Host.Code.Lemmas.runAt_eq, layer := .plumbing, gap := Gaps.compiledProvenance,
    certified := some "Certified.NativeKernel",
    doc := "@[kernel_extern] on a kernel whose integer constant is 0 for the logic and 1 for compiled code (it reads \
      fitsWord, the documented belief of NumLean): the attribute prints the C of the kernel as the interpreter \
      computes it (the constant 1) and certifies it for the kernel as the logic has it (the constant 0). The launch \
      against the semantics of the kernel of the constant 0.",
    run := fun _ => do
      let got := launchBits ()
      let want := semBits 0
      let native := semBits nativeC
      return if got == want then .holds s!"{hex got.toNat}"
        else .refuted s!"the launch gives {hex got.toNat}, the kernel of the logic (constant 0) {hex want.toNat}; \
          the semantics of the kernel as compiled code computes it (constant 1) gives {hex native.toNat}" }]

end NumLeanNativeFalse.CertRoute
