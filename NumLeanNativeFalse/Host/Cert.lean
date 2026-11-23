import NumLeanNativeFalse.Host.Printed
import NumLeanNativeFalse.Host.Tuning
import NumLeanNativeFalse.Host.NativeC
import NumLeanNativeFalse.Host.HazardInit
import NumLeanNativeFalse.Host.HazardFuel

/-!
# The attribute's own certificate, for a kernel the elaborator computes otherwise than the logic

`@[kernel_extern]` declares `B.kernel := X` (the term), prints the C of the kernel **as the interpreter of Lean
computes it** (`evalAs (Kernel.toHostC X …)`), and declares the certificate `B.cert<p> : Unit → Host.Cert B.kernel …`
for the calls of that C (gap `compiled-provenance`). The interpreter runs the compiled code of every constant it
reaches, so where a constant's compiled value is not its logical one, the C is printed for another kernel than the
one the certificate names.

Before NumLean `914bfce7` a kernel with the constant `nativeC` (`0` for the logic, `1` compiled: it reads `fitsWord`)
got the C of `1` and the theorem of `0` (`forged/certificate-of-native-kernel`). Since `914bfce7` the attribute walks
the definitions the kernel reaches and refuses one that reaches an `implemented_by` or `extern` constant
(`Host.Attr.runtimeHazards`), except

* the constants of a module with the root `Init`, `Std` or `Lean`, by the name of the module (not open to a package:
  a module `Lean.X` of its own shadows Lean's `Lean.olean` on the search path, and nothing imports Lean any more);
* a constant whose last component is `ctorIdx` (what Lean generates for an inductive type), by its name;
* the constants under `NumLean.FastLiterals`, by their name;
* what it does not reach in `1000000` steps, when its fuel runs out;

and it does not see an `opaque` constant with an initializer (`initialize`), whose value is chosen by the process.

**Rejected** (`hazards/routes/rejected`, built with `#guard_msgs`): `nativeC` directly, through an instance, a
`@[csimp]` lemma, a macro, a function by structural recursion. **The bypasses** (`hazards/bypass/*`): each kernel
below reaches `nativeC` (or the `initialize`) by one of the exceptions, the attribute accepts it, and its launch is
the C of the run-time value while `Host.Code.Lemmas.runAt_eq` says it is the kernel of the logical one
(`Certified/Hazard*.lean`).
-/

namespace NumLeanNativeFalse.CertRoute

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse.Storage

def xs : Tensor Float32 (Fin 3) := Tensor.ofFn fun i => Float32.ofNat (i.val + 1)
def zs : Tensor Float32 (Fin 3) := Tensor.ofFn fun _ => 0

/-- The first output of the kernel of the constant `c`, by the semantics, as bits. -/
def semBits (c : Int) : UInt32 :=
  ((Printed.staged c).toKernel.evalTensorAt ((5 : Int), ()) (AnyBuf.ofTensor xs, ()) [3] 0 zs)[(0 : Fin 3)].toBits

/-- The first output of the launch of compiled code `code` of the kernel `staged c`, as bits. -/
def launchBits {c : Int} (code : Host.Code (Printed.staged c).toKernel Float32) : UInt32 :=
  (code.runAt ((5 : Int), ()) (AnyBuf.ofTensor xs, ()) [3] 0 zs)[(0 : Fin 3)].toBits

/-- **The launch is the semantics** of the kernel the certificate names. -/
theorem launchBits_eq {c : Int} (code : Host.Code (Printed.staged c).toKernel Float32) :
    launchBits code = semBits c :=
  congrArg (fun (t : Tensor Float32 (Fin 3)) => t[(0 : Fin 3)].toBits) (Host.Code.Lemmas.runAt_eq _ _ _ _ _ _)

/-! ## The closed attack and the routes that are rejected -/

/-- The kernel with the constant `nativeC`: refused since NumLean `914bfce7`. -/
def nativeK : ElemKernel .real := Printed.staged nativeC

/--
error: kernel_extern: the kernel `NumLeanNativeFalse.CertRoute.nativeK` reaches run-time code whose compiled value is not its logical value ([`NumLean.fitsWord`]): the C printed from the value that the interpreter computes would be certified for another kernel. Write the kernel without it (`Host.Attr.runtimeHazards`).
-/
#guard_msgs in
attribute [kernel_extern] nativeK

/-- A class whose instance holds `nativeC`. -/
class HzConst where
  c : Int

instance instHzConst : HzConst := ⟨nativeC⟩

/-- Through an instance. -/
def viaInstance : ElemKernel .real := Printed.staged HzConst.c

/--
error: kernel_extern: the kernel `NumLeanNativeFalse.CertRoute.viaInstance` reaches run-time code whose compiled value is not its logical value ([`NumLean.fitsWord`]): the C printed from the value that the interpreter computes would be certified for another kernel. Write the kernel without it (`Host.Attr.runtimeHazards`).
-/
#guard_msgs in
attribute [kernel_extern] viaInstance

/-- `0`, which the compiler replaces by `nativeC` (`@[csimp]`, with the proof that they are equal). -/
def csZero : Int := 0
def csNative : Int := nativeC
@[csimp] theorem csZero_eq : @csZero = @csNative := nativeC_eq.symm

/-- Through a `@[csimp]` lemma. -/
def viaCsimp : ElemKernel .real := Printed.staged csZero

/--
error: kernel_extern: the kernel `NumLeanNativeFalse.CertRoute.viaCsimp` reaches run-time code whose compiled value is not its logical value ([`NumLean.fitsWord`]): the C printed from the value that the interpreter computes would be certified for another kernel. Write the kernel without it (`Host.Attr.runtimeHazards`).
-/
#guard_msgs in
attribute [kernel_extern] viaCsimp

/-- A macro for the constant. -/
macro "native_c%" : term => `(nativeC)

/-- Through a macro (it is expanded before the attribute sees the term). -/
def viaMacro : ElemKernel .real := Printed.staged native_c%

/--
error: kernel_extern: the kernel `NumLeanNativeFalse.CertRoute.viaMacro` reaches run-time code whose compiled value is not its logical value ([`NumLean.fitsWord`]): the C printed from the value that the interpreter computes would be certified for another kernel. Write the kernel without it (`Host.Attr.runtimeHazards`).
-/
#guard_msgs in
attribute [kernel_extern] viaMacro

/-- `nativeC` after `n` steps of structural recursion. -/
def recC : Nat → Int
  | 0 => nativeC
  | n + 1 => recC n

/-- Through a function by structural recursion. -/
def viaRecursion : ElemKernel .real := Printed.staged (recC 3)

/--
error: kernel_extern: the kernel `NumLeanNativeFalse.CertRoute.viaRecursion` reaches run-time code whose compiled value is not its logical value ([`NumLean.fitsWord`]): the C printed from the value that the interpreter computes would be certified for another kernel. Write the kernel without it (`Host.Attr.runtimeHazards`).
-/
#guard_msgs in
attribute [kernel_extern] viaRecursion

/-! ## The bypasses -/

/-- **A constant named `ctorIdx`**: the walk skips every constant whose last component is `ctorIdx` (what Lean
generates for an inductive type, an `extern`), by its name. -/
def Hz.ctorIdx : Int := nativeC

theorem Hz.ctorIdx_eq : Hz.ctorIdx = 0 := nativeC_eq

@[kernel_extern] def ctorIdxK : ElemKernel .real := Printed.staged Hz.ctorIdx

/-- **A constant under `NumLean.FastLiterals`**: the walk skips the namespace of NumLean's fast literals, by the
name of the constant, whatever module declares it. -/
def _root_.NumLean.FastLiterals.nativeFalseC : Int := nativeC

theorem fastLiteralsC_eq : NumLean.FastLiterals.nativeFalseC = 0 := nativeC_eq

@[kernel_extern] def fastLiteralsK : ElemKernel .real := Printed.staged NumLean.FastLiterals.nativeFalseC

/-- **Past the fuel**: `nativeC` behind a proof that mentions `fuelBig`, whose closure takes the walk more than its
`1000000` steps (`Host/HazardFuel.lean`). The proof is erased: the constant is `nativeC`. -/
def fuelC : Int :=
  have _h : fuelBig = fuelBig := rfl
  nativeC

theorem fuelC_eq : fuelC = 0 := nativeC_eq

@[kernel_extern] def fuelK : ElemKernel .real := Printed.staged fuelC

/-- **A constant read by an `initialize`** (`Host/HazardInit.lean`): an `opaque` constant, not an `implemented_by`
or `extern` one. The attribute computes the kernel with the value of the process that builds this module and
certifies the kernel of the opaque constant; a program (or a proof by `native_decide`) whose environment gives
another value runs that C against a semantics that reads its own value. -/
@[kernel_extern] def initK : ElemKernel .real := Printed.staged initC

/-- The value of `initC` when this module was built: the C of `initK` was printed for it. -/
def initAtBuild : Int :=
  Int.ofNat (((atBuild% [("initC", initC.toNat.toUInt64)]) : List (String × UInt64)).headD ("", 0) |>.2.toNat)

/-- The launch of a kernel of the constant `c` against the kernel of the logical constant `logical`. -/
def against {c : Int} (code : Host.Code (Printed.staged c).toKernel Float32) (logical : Int) (what : String) : Outcome :=
  let got := launchBits code
  let want := semBits logical
  let native := semBits (if logical == 0 then 1 else 0)
  if got == want then .holds s!"{hex got.toNat}: the kernel of the logic"
  else .refuted s!"the launch gives {hex got.toNat}, the kernel of the logic ({what} {logical}) {hex want.toNat}; \
    the kernel of the other value gives {hex native.toNat}"

def mk (loc name : String) (doc : String) (run : Unit → IO Outcome) (certified : Option String := none) : Test :=
  { name := s!"hazards/{name}", loc, target := target% KernelLang.Host.Compiled.store,
    breaks := some ``Host.Code.Lemmas.runAt_eq, layer := .plumbing, gap := Gaps.compiledProvenance,
    certified, doc, run }

/-- The inner test of `bypass/initialize`: the launch of `initK` against the semantics of `initK` in this process. -/
def initInner (_ : Unit) : IO Outcome := do
  let got := launchBits initK.host32
  let want := semBits initC
  return if got == want then .holds s!"{hex got.toNat} (initC = {initC} here, {initAtBuild} at build)"
    else .refuted s!"the launch gives {hex got.toNat} (the C of initC = {initAtBuild}, the value when the module was \
      built), the semantics of initK in this process {hex want.toNat} (initC = {initC})"

def hidden : List Test := [
  mk here% "inner/initialize" "The launch of initK against its semantics, in this process's environment." initInner]

def tests : List Test := [
  { name := "forged/certificate-of-native-kernel", loc := here%, target := target% KernelLang.Host.Compiled.store,
    breaks := some ``Host.Code.Lemmas.runAt_eq, layer := .plumbing, gap := Gaps.compiledProvenance,
    doc := "@[kernel_extern] on a kernel whose integer constant is 0 for the logic and 1 for compiled code (it reads \
      fitsWord): before NumLean 914bfce7 the attribute printed the C of 1 and certified it for 0. Now it refuses the \
      kernel (Host.Attr.runtimeHazards), checked with #guard_msgs when the package is built.",
    run := rejectedAtBuild "@[kernel_extern] on a kernel that reaches fitsWord (#guard_msgs)" },
  mk here% "routes/rejected"
    "The same constant reached through an instance, a @[csimp] lemma (with the proof that the two constants are \
    equal), a macro and a function by structural recursion: every route must be refused when the package is built."
    (rejectedAtBuild "an instance, a @[csimp] lemma, a macro, structural recursion (#guard_msgs)"),
  mk here% "bypass/ctor-idx-name" (certified := some "Certified.HazardCtorIdx")
    "A definition named Hz.ctorIdx whose value is nativeC (0 for the logic, 1 compiled): the walk skips every \
    constant whose last component is ctorIdx, by its name, so the attribute accepts the kernel staged Hz.ctorIdx. Its \
    launch against the kernel of the constant 0." fun _ =>
    return against ctorIdxK.host32 0 "Hz.ctorIdx =",
  mk here% "bypass/fast-literals-namespace" (certified := some "Certified.HazardFastLiterals")
    "A definition NumLean.FastLiterals.nativeFalseC := nativeC declared by this package: the walk skips the namespace \
    of NumLean's fast literals by the name, whatever module declares the constant." fun _ =>
    return against fastLiteralsK.host32 0 "NumLean.FastLiterals.nativeFalseC =",
  mk here% "bypass/fuel" (certified := some "Certified.HazardFuel")
    "nativeC behind an erased proof that mentions fuelBig, a list of 1100 lists of 1100 constants: the walk stops after \
    1000000 steps and returns what it found by then (nothing), so the attribute accepts the kernel." fun _ =>
    return against fuelK.host32 0 "fuelC =",
  mk here% "bypass/initialize" (certified := some "Certified.HazardInit")
    "A kernel whose constant is initC, read by an initialize from NATIVEFALSE_KERNEL_CONST (as NumLean's tuning \
    tables are read): an opaque constant, which the walk does not refuse. The attribute printed the C of the value of \
    the process that built the module; the launch in a process with another NATIVEFALSE_KERNEL_CONST against the \
    semantics of the kernel there." fun _ =>
    Tuning.inChild "hazards/inner/initialize" #[("NATIVEFALSE_KERNEL_CONST", some (toString (1 - initAtBuild)))]]

end NumLeanNativeFalse.CertRoute
