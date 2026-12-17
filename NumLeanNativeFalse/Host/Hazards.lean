import NumLeanNativeFalse.Host.Printed
import NumLeanNativeFalse.Host.NativeC
import NumLeanNativeFalse.Host.HazardInit

/-!
# Kernels whose constants have another value in compiled code than in the logic

Up to NumLean rc2 `@[kernel_extern]` printed the C of a kernel **as the interpreter of Lean computed it** and certified it for the
kernel of the logic (gap `compiled-provenance`). `nativeC` is `0` for the logic and `1` compiled (it reads `fitsWord`), so the C
of one kernel carried the theorem of another: a proof of `False`. The attribute walked the definitions that a kernel reaches and
refused such constants; this package went around the walk six times (a constant named `ctorIdx`, one under
`NumLean.FastLiterals`, a closure larger than the fuel, an `initialize`, a `@[csimp]` replacement of a constant of `Init`, one that
was local to a section). **NumLean `4b57c87f` deleted the attribute and the walk**: a launch prints the kernel that it is given when
it is launched, so the code and the semantics are of one object. Here every route is launched and compared with the semantics of
that object.

What is left is the belief `fitsWord` itself (test `storage/…`): the object of `staged nativeC` is the kernel of `1`.
-/

namespace NumLeanNativeFalse.CertRoute

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse.Storage

/-- A class whose instance holds `nativeC`. -/
class HzConst where
  c : Int

instance instHzConst : HzConst := ⟨nativeC⟩

/-- `0`, which the compiler replaces by `nativeC` (`@[csimp]`, with the proof that they are equal). -/
def csZero : Int := 0
def csNative : Int := nativeC
@[csimp] theorem csZero_eq : @csZero = @csNative := nativeC_eq.symm

/-- `nativeC` after `n` steps of structural recursion. -/
def recC : Nat → Int
  | 0 => nativeC
  | n + 1 => recC n

/-- A constant with the name of what Lean generates for an inductive type. -/
def Hz.ctorIdx : Int := nativeC

/-- A constant in the namespace of NumLean's fast literals. -/
def _root_.NumLean.FastLiterals.nativeFalseC : Int := nativeC

/-- The sign, plus `nativeC`. -/
def signN (i : Int) : Int := i.sign + nativeC

theorem sign_eq_signN : @Int.sign = @signN := by
  funext i
  simp [signN, nativeC_eq]

section
attribute [local csimp] sign_eq_signN

/-- **A `@[csimp]` replacement of a constant of Lean's library**: `0` for the logic, `1` compiled. -/
def coreC : Int := Int.sign 5 - 1

end

theorem coreC_eq : coreC = 0 := rfl

def lcZero : Int := 0
theorem lcZero_eq : @lcZero = @nativeC := nativeC_eq.symm

section
attribute [local csimp] lcZero_eq

/-- **A replacement that is active in one section only**: compiled there, this is `nativeC`. -/
def localC : Int := lcZero

end

theorem localC_eq : localC = 0 := rfl

/-- The kernel of the constant `c`, launched against the semantics of the same object. -/
def staged (c : Int) : Outcome :=
  let x : Tensor Float32 (Fin 3) := Tensor.ofFn fun i => Float32.ofNat (i.val + 1)
  launch p32 (Printed.staged c) ((5 : Int), ()) (AnyBuf.ofTensor x, ()) [3] (vec 3 fun _ => 0)

def mk (loc name : String) (doc : String) (run : Unit → IO Outcome) (certified : Option String := none) : Test :=
  { name := s!"hazards/{name}", loc, target := target% KernelLang.Host.Jit.launchWith,
    breaks := some ``Kernel.Lemmas.run_eq, layer := .plumbing, gap := Gaps.compiledProvenance, certified, doc, run }

def tests : List Test := [
  mk here% "routes"
    "Kernels whose constant is 0 for the logic and 1 compiled, reached directly, through an instance, a @[csimp] lemma and \
    structural recursion, each launched against the semantics of the object that is launched. NumLean rc2 refused to certify \
    their C (Host.Attr.runtimeHazards); now no certificate exists."
    fun _ => return cases [("nativeC", staged nativeC), ("an instance", staged HzConst.c), ("a @[csimp] lemma", staged csZero),
      ("structural recursion", staged (recC 3))],
  mk here% "bypass/names"
    "The same constant as Hz.ctorIdx and as NumLean.FastLiterals.nativeFalseC, two names that the walk of NumLean 914bfce7 did not \
    look at (two proofs of False)."
    fun _ => return cases [("Hz.ctorIdx", staged Hz.ctorIdx), ("FastLiterals", staged NumLean.FastLiterals.nativeFalseC)],
  mk here% "bypass/initialize"
    "A kernel whose constant is read by an initialize from NATIVEFALSE_KERNEL_CONST, in this process. Up to NumLean 914bfce7 \
    the C of the value at build time ran against the semantics of the value of the process."
    fun _ => return staged initC,
  mk here% "bypass/csimp-core"
    "A kernel whose constant is Int.sign 5 - 1, compiled under a @[csimp] lemma (proved) that replaces Int.sign by a function that adds \
    nativeC. NumLean rc2 certified the C of 1 for the kernel of 0: a proof of False (Certified.HazardCsimpCore), closed by NumLean 4b57c87f."
    fun _ => return staged coreC,
  mk here% "bypass/csimp-local"
    "A kernel whose constant was compiled under a local @[csimp] lemma (lcZero = nativeC). NumLean rc2 looked for the \
    replacements where the attribute ran and found none: a proof of False (Certified.HazardCsimpLocal), closed by NumLean 4b57c87f."
    fun _ => return staged localC]

end NumLeanNativeFalse.CertRoute
