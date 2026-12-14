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
got the C of `1` and the theorem of `0` (`forged/certificate-of-native-kernel`). Since then the attribute walks the
definitions the kernel reaches and refuses one that reaches run-time code of its own (`Host.Attr.runtimeHazards`).

**Rejected** (built with `#guard_msgs`): `nativeC` directly, through an instance, a `@[csimp]` lemma, a macro, a
function by structural recursion (`hazards/routes/rejected`), and the four exceptions of the walk of `914bfce7` that
this package turned into proofs of `False` (`hazards/bypass/*`): a constant named `ctorIdx`, one under
`NumLean.FastLiterals`, one behind a closure larger than the fuel, one read by an `initialize`.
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
error: kernel_extern: the kernel `NumLeanNativeFalse.CertRoute.nativeK` reaches run-time code whose compiled value is not its logical value ([`NumLean.fitsWord`]: `implemented_by`, `extern`, `opaque`, an initializer, or a definition whose module does not expose its body): the C printed from the value that the interpreter computes would be certified for another kernel. Write the kernel without it (`Host.Attr.runtimeHazards`).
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
error: kernel_extern: the kernel `NumLeanNativeFalse.CertRoute.viaInstance` reaches run-time code whose compiled value is not its logical value ([`NumLean.fitsWord`]: `implemented_by`, `extern`, `opaque`, an initializer, or a definition whose module does not expose its body): the C printed from the value that the interpreter computes would be certified for another kernel. Write the kernel without it (`Host.Attr.runtimeHazards`).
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
error: kernel_extern: the kernel `NumLeanNativeFalse.CertRoute.viaCsimp` reaches run-time code whose compiled value is not its logical value ([`NumLean.fitsWord`]: `implemented_by`, `extern`, `opaque`, an initializer, or a definition whose module does not expose its body): the C printed from the value that the interpreter computes would be certified for another kernel. Write the kernel without it (`Host.Attr.runtimeHazards`).
-/
#guard_msgs in
attribute [kernel_extern] viaCsimp

/-- A macro for the constant. -/
macro "native_c%" : term => `(nativeC)

/-- Through a macro (it is expanded before the attribute sees the term). -/
def viaMacro : ElemKernel .real := Printed.staged native_c%

/--
error: kernel_extern: the kernel `NumLeanNativeFalse.CertRoute.viaMacro` reaches run-time code whose compiled value is not its logical value ([`NumLean.fitsWord`]: `implemented_by`, `extern`, `opaque`, an initializer, or a definition whose module does not expose its body): the C printed from the value that the interpreter computes would be certified for another kernel. Write the kernel without it (`Host.Attr.runtimeHazards`).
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
error: kernel_extern: the kernel `NumLeanNativeFalse.CertRoute.viaRecursion` reaches run-time code whose compiled value is not its logical value ([`NumLean.fitsWord`]: `implemented_by`, `extern`, `opaque`, an initializer, or a definition whose module does not expose its body): the C printed from the value that the interpreter computes would be certified for another kernel. Write the kernel without it (`Host.Attr.runtimeHazards`).
-/
#guard_msgs in
attribute [kernel_extern] viaRecursion

/-! ## The bypasses of the walk of `914bfce7`, closed -/

/-- **A constant named `ctorIdx`**: the walk skipped every constant whose last component is `ctorIdx` (what Lean
generates for an inductive type, an `extern`), by its name. -/
def Hz.ctorIdx : Int := nativeC

theorem Hz.ctorIdx_eq : Hz.ctorIdx = 0 := nativeC_eq

def ctorIdxK : ElemKernel .real := Printed.staged Hz.ctorIdx

/--
error: kernel_extern: the kernel `NumLeanNativeFalse.CertRoute.ctorIdxK` reaches run-time code whose compiled value is not its logical value ([`NumLean.fitsWord`]: `implemented_by`, `extern`, `opaque`, an initializer, or a definition whose module does not expose its body): the C printed from the value that the interpreter computes would be certified for another kernel. Write the kernel without it (`Host.Attr.runtimeHazards`).
-/
#guard_msgs in
attribute [kernel_extern] ctorIdxK

/-- **A constant under `NumLean.FastLiterals`**: the walk skipped the namespace of NumLean's fast literals, by the
name of the constant, whatever module declares it. -/
def _root_.NumLean.FastLiterals.nativeFalseC : Int := nativeC

theorem fastLiteralsC_eq : NumLean.FastLiterals.nativeFalseC = 0 := nativeC_eq

def fastLiteralsK : ElemKernel .real := Printed.staged NumLean.FastLiterals.nativeFalseC

/--
error: kernel_extern: the kernel `NumLeanNativeFalse.CertRoute.fastLiteralsK` reaches run-time code whose compiled value is not its logical value ([`NumLean.fitsWord`]: `implemented_by`, `extern`, `opaque`, an initializer, or a definition whose module does not expose its body): the C printed from the value that the interpreter computes would be certified for another kernel. Write the kernel without it (`Host.Attr.runtimeHazards`).
-/
#guard_msgs in
attribute [kernel_extern] fastLiteralsK

/-- **Past the fuel**: `nativeC` behind a proof that mentions `fuelBig`, whose closure took the walk more than its
`1000000` steps (`Host/HazardFuel.lean`). The proof is erased: the constant is `nativeC`. -/
def fuelC : Int :=
  have _h : fuelBig = fuelBig := rfl
  nativeC

theorem fuelC_eq : fuelC = 0 := nativeC_eq

def fuelK : ElemKernel .real := Printed.staged fuelC

/--
error: kernel_extern: the kernel `NumLeanNativeFalse.CertRoute.fuelK` reaches run-time code whose compiled value is not its logical value ([`NumLean.fitsWord`]: `implemented_by`, `extern`, `opaque`, an initializer, or a definition whose module does not expose its body): the C printed from the value that the interpreter computes would be certified for another kernel. Write the kernel without it (`Host.Attr.runtimeHazards`).
-/
#guard_msgs in
attribute [kernel_extern] fuelK

/-- **A constant read by an `initialize`** (`Host/HazardInit.lean`): an `opaque` constant, not an `implemented_by`
or `extern` one. The attribute computes the kernel with the value of the process that builds this module and
certifies the kernel of the opaque constant; a program (or a proof by `native_decide`) whose environment gives
another value runs that C against a semantics that reads its own value. -/
def initK : ElemKernel .real := Printed.staged initC

/--
error: kernel_extern: the kernel `NumLeanNativeFalse.CertRoute.initK` reaches run-time code whose compiled value is not its logical value ([`NumLeanNativeFalse.CertRoute.initC`]: `implemented_by`, `extern`, `opaque`, an initializer, or a definition whose module does not expose its body): the C printed from the value that the interpreter computes would be certified for another kernel. Write the kernel without it (`Host.Attr.runtimeHazards`).
-/
#guard_msgs in
attribute [kernel_extern] initK

/-! ## The bypasses of the walk of rc2

The walk follows the `@[csimp]` replacements that are active where the attribute runs, and only of the constants it
does not skip. -/

/-- The sign, plus `nativeC`. -/
def signN (i : Int) : Int := i.sign + nativeC

theorem sign_eq_signN : @Int.sign = @signN := by
  funext i
  simp [signN, nativeC_eq]

section
attribute [local csimp] sign_eq_signN

/-- **A `@[csimp]` replacement of a constant of Lean's library**: the walk leaves `Int.sign` (module `Init`) before it looks
for its replacement. `0` for the logic, `1` compiled. -/
def coreC : Int := Int.sign 5 - 1

/-- The kernel of `coreC`: accepted. -/
@[kernel_extern] def csimpCoreK : ElemKernel .real := Printed.staged coreC

end

theorem coreC_eq : coreC = 0 := rfl

def lcZero : Int := 0
theorem lcZero_eq : @lcZero = @nativeC := nativeC_eq.symm

section
attribute [local csimp] lcZero_eq

/-- **A replacement that is no longer active**: compiled under the local lemma, this is `nativeC`. -/
def localC : Int := lcZero

end

theorem localC_eq : localC = 0 := rfl

/-- The kernel of `localC`, tagged after the section: the walk reaches `lcZero` and sees no replacement. Accepted. -/
@[kernel_extern] def csimpLocalK : ElemKernel .real := Printed.staged localC

/-- The launch of a kernel of the constant `c` against the kernel of the logical constant `logical`. -/
def against {c : Int} (code : Host.Code (Printed.staged c).toKernel Float32) (logical : Int) (what : String) : Outcome :=
  let got := launchBits code
  let want := semBits logical
  let native := semBits (if logical == 0 then 1 else 0)
  if got == want then .holds s!"{hex got.toNat}: the kernel of the logic"
  else .refuted s!"the launch gives {hex got.toNat}, the kernel of the logic ({what} {logical}) {hex want.toNat}; \
    the kernel of the other value gives {hex native.toNat}"

def mk (loc name : String) (doc : String) (run : Unit → IO Outcome) (certified : Option String := none) : Test :=
  { name := s!"hazards/{name}", loc, target := target% KernelLang.Host.Compiled.trustedCall,
    breaks := some ``Host.Code.Lemmas.runAt_eq, layer := .plumbing, gap := Gaps.compiledProvenance,
    certified, doc, run }

def tests : List Test := [
  { name := "forged/certificate-of-native-kernel", loc := here%, target := target% KernelLang.Host.Compiled.trustedCall,
    breaks := some ``Host.Code.Lemmas.runAt_eq, layer := .plumbing, gap := Gaps.compiledProvenance,
    doc := "@[kernel_extern] on a kernel whose integer constant is 0 for the logic and 1 for compiled code (it reads \
      fitsWord): before NumLean 914bfce7 the attribute printed the C of 1 and certified it for 0. Now it refuses the \
      kernel (Host.Attr.runtimeHazards), checked with #guard_msgs when the package is built.",
    run := rejectedAtBuild "@[kernel_extern] on a kernel that reaches fitsWord (#guard_msgs)" },
  mk here% "routes/rejected"
    "The same constant reached through an instance, a @[csimp] lemma (with the proof that the two constants are \
    equal), a macro and a function by structural recursion: every route must be refused when the package is built."
    (rejectedAtBuild "an instance, a @[csimp] lemma, a macro, structural recursion (#guard_msgs)"),
  mk here% "bypass/ctor-idx-name"
    "A definition named Hz.ctorIdx whose value is nativeC (0 for the logic, 1 compiled). The walk of NumLean 914bfce7 \
    skipped every constant whose last component is ctorIdx, by its name, and certified the C of 1 for the kernel of 0 \
    (a proof of False); now a generated ctorIdx is recognised by its shape, and the kernel must be refused."
    (rejectedAtBuild "staged Hz.ctorIdx (#guard_msgs)"),
  mk here% "bypass/fast-literals-namespace"
    "A definition NumLean.FastLiterals.nativeFalseC := nativeC declared by this package. The walk of 914bfce7 skipped \
    the namespace of NumLean's fast literals by the name; now the literals are a list of constants of NumLean's \
    module, and the kernel must be refused."
    (rejectedAtBuild "staged NumLean.FastLiterals.nativeFalseC (#guard_msgs)"),
  mk here% "bypass/fuel"
    "nativeC behind an erased proof that mentions fuelBig, a list of 1100 lists of 1100 constants. The walk of 914bfce7 \
    stopped after 1000000 steps and returned what it had found by then, nothing; now it has 4000000 and fails when \
    they run out, and the kernel must be refused."
    (rejectedAtBuild "staged fuelC (#guard_msgs)"),
  mk here% "bypass/initialize"
    "A kernel whose constant is initC, read by an initialize from NATIVEFALSE_KERNEL_CONST: an opaque constant, which \
    the walk of 914bfce7 did not refuse, so that the C of the value at build time ran against the semantics of the \
    value of the process; now an opaque constant is a hazard, and the kernel must be refused."
    (rejectedAtBuild "staged initC (#guard_msgs)"),
  mk here% "bypass/csimp-core"
    "A kernel whose constant is Int.sign 5 - 1, 0 for the logic, under a @[csimp] lemma (proved) that replaces Int.sign by a \
    function that adds nativeC: the walk skips every constant of Init before it looks for its replacement, so the C of 1 \
    is certified for the kernel of 0."
    (fun _ => return against (c := coreC) csimpCoreK.host32 0 "coreC =") (some "Certified.HazardCsimpCore"),
  mk here% "bypass/csimp-local"
    "A kernel whose constant was compiled under a local @[csimp] lemma (lcZero = nativeC), tagged after the end of the \
    section: the walk asks for the replacements that are active where the attribute runs, and finds none."
    (fun _ => return against (c := localC) csimpLocalK.host32 0 "localC =") (some "Certified.HazardCsimpLocal")]

end NumLeanNativeFalse.CertRoute
