import NumLeanNativeFalse.Gaps

/-!
# A launch of compiled code against its specification

`Host.Jit.launchWith` and `launchNewWith` are the trusted launches of the host backend: logically the reference semantics
(`Kernel.evalTensorAt`); at run time the C that NumLean prints from the kernel (`Host.Jit.text`), registered by a module or
compiled when the program runs. `launch` runs a per-element kernel as a user does, through the backend of the scalar
(`KernelOps`), into an output with contents (`Kernel.run`) and into a fresh one (`ElemKernel.runFlat`), and compares every
scalar with the semantics, bit for bit. The semantics is computed by the interpreter of kernels, in compiled Lean.

**What ran is checked too** (`entryWord`): the interpreter takes the place of the compiled code silently when there is none or
the test of the launch refuses, so a launch that must run C and does not is an error, and a C test that is less safe than the
test of the logic (`Host.verdict`) is a refutation.
-/

namespace NumLeanNativeFalse

open NumLean NumLean.KernelLang NumLean.Tensor

/-- A precision: the bits of a scalar, and how to show one. -/
structure Prec (R : Type) where
  name : String
  bits : R → UInt64
  fmt : R → String
  ofFloat : Float → R

def p32 : Prec Float32 := ⟨"Float32", fun x => (bits32 x).toUInt64, show32, Float.toFloat32⟩
def p64 : Prec Float := ⟨"Float64", bits64, show64, id⟩

def verdictName : Host.Verdict → String
  | .i64 => "bounds tests" | .i64In => "no bounds tests" | .semantics => "the semantics (no C)"

/-- A verdict as the C of an entry gives it: `0` the semantics, `1` with bounds tests, `2` without. -/
def verdictWord : Host.Verdict → Nat
  | .semantics => 0 | .i64 => 1 | .i64In => 2

section
variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [HasDefaultFlatRepr R Rs] [ArrayType Rs R]

/-- The entries of a flat tensor. -/
def arr {m : Nat} (t : Tensor R (Fin m)) : Array R := (List.finRange m).toArray.map fun i => t[i]

/-- A tensor from a function of the position. -/
def vec (n : Nat) (f : Nat → R) : Tensor R (Fin n) := Tensor.ofFn fun i => f i.val

/-- Distinct small values: `f(i) = (i + off) / 4`, exact at both precisions. -/
def marks (X : Prec R) (n : Nat) (off : Nat := 1) : Tensor R (Fin n) :=
  vec n fun i => X.ofFloat ((Float.ofNat (i + off)) / 4)

/-- The run-time body of `entryWord`. -/
unsafe def entryWordImpl [HasHostScalar R Rs] (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m)) (proved : Bool) : Nat :=
  match HasHostScalar.hostScalar (R := R) (Rs := Rs) with
  | none => 0
  | some hs =>
    let c := Host.Jit.Prepared.ofKernelMemo k
    let c' : Host.Jit.Prepared c.kern := unsafeCast c
    let outs : Outs R [m] := (init, ())
    (Host.Jit.ctxWord (c'.begin_ hs (unsafeCast params) (unsafeCast ins) gdims outs proved) 1).toNat

/-- **What the entry of a kernel, in C, decides of a launch** (`verdictWord`; `0` also when there is no compiled code). An
observation of this process, for the harness only: no theorem mentions it. -/
@[implemented_by entryWordImpl]
opaque entryWord [HasHostScalar R Rs] (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m)) (proved : Bool) : Nat

end

/-- A kernel that the JIT has code for wherever it compiles at all. -/
def plainKernel : ElemKernel .real := kernel% [x] => return x[gid] + x[gid]

/-- The JIT works in this process: it is on and has a C compiler (an observation, as `entryWord`). -/
def jitWorks (_ : Unit) : Bool :=
  let x : Tensor Float (Fin 1) := vec 1 fun _ => 1
  entryWord plainKernel.toKernel () (AnyBuf.ofTensor x, ()) [1] x false != 0

section

variable {R Rs : Type} {Rt : {r : Rank} → Shape r → Type} [ROps R] [SmallTensorOps R Rt]
  [HasDefaultFlatRepr R Rs] [ArrayType Rs R]

/-- **The test of a launch in C against the test of the logic**: an outcome when they disagree, else what to say of the launch.
`proved`: the launch has the proof of the preconditions. -/
def ranAs [HasHostScalar R Rs] (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat) {m : Nat}
    (init : Tensor R (Fin m)) (proved : Bool := false) : Except Outcome String :=
  let v := Host.verdict k params ins gdims [m] proved
  let e := entryWord k params ins gdims init proved
  if e > verdictWord v then
    .error (.refuted s!"the test in C gives {e} (2: no bounds tests, 1: bounds tests), the test of the logic {verdictWord v}")
  else if e == verdictWord v then .ok (verdictName v)
  else if e == 0 && v != .semantics then
    if !jitWorks () then .ok "the semantics (no JIT)"
    else if k.bound.isSome then .ok s!"the semantics (the C refuses, the logic allows {verdictName v})"
    else .error (.error "no compiled code for this kernel")
  else .ok s!"bounds tests (the logic allows none)"

unsafe def lastingImpl (k : Kernel) : { K : Kernel // K = k } :=
  unsafeCast (unsafeBaseIO (Runtime.markPersistent (unsafeCast k : Unit × Unit)))

/-- **The same kernel as an object that lives as long as the process**, as a constant of a program does: the launches in one call of C
(`Host.Jit.launchOne`, `launchOneIn`) serve such objects only, from their second launch on. A kernel that a test makes is otherwise
launched the general way each time. -/
@[implemented_by lastingImpl]
def lasting (k : Kernel) : { K : Kernel // K = k } := ⟨k, rfl⟩

unsafe def shortImpl [HasHostScalar R Rs] (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    (m : Nat) : Bool :=
  match HasHostScalar.hostScalar (R := R) (Rs := Rs) with
  | none => false
  | some hs => !(Host.Jit.launchOne k (Host.Jit.precSlot (Host.Jit.precOf hs.prec)) false params ins gdims m).isNone

/-- Whether `Host.Jit.launchOne` serves this launch into one fresh output (a diagnostic: no value of the logic). -/
@[implemented_by shortImpl]
opaque short [HasHostScalar R Rs] (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
  (m : Nat) : Bool

/-- `gdims`, after `a` is computed: two launches that differ in nothing would be one for the compiler. -/
@[noinline] def after {α : Type} (a : Array α) (gdims : List Nat) : List Nat := if a.size == 1234567891 then [] else gdims

/-- **One launch of compiled code against its specification**: into an output with the contents `init`, and twice into a fresh one
by a kernel object that lasts (`lasting`): the general way, then in one call of C (`Host.Jit.launchOne`). -/
def launch [HasHostScalar R Rs] (X : Prec R) {out : Ty} (k : ElemKernel out) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m)) : Outcome :=
  let K := k.toKernel
  let spec := arr (K.evalTensorAt params ins gdims 0 init)
  let got := arr (K.run params ins gdims init (ElemKernel.Lemmas.independent_toKernel k params _ gdims m))
  let zeros : Tensor R (Fin (axesSize gdims * out.outWidth)) := Tensor.ofFn fun _ => 0
  let specNew := arr (K.evalTensorAt params ins gdims 0 zeros)
  let ⟨K', hK⟩ := lasting K
  let gotNew := arr (k.runFlat params ins gdims K' hK)
  let gotAgain := arr (k.runFlat params ins (after gotNew gdims) K' hK)
  let gotAgain := if gotAgain.size == gotNew.size then gotAgain else #[]
  match ranAs K params ins gdims init with
  | .error o => o
  | .ok said =>
    match compareBy X.bits X.fmt spec got s!"{X.name}, the launch: {said}",
        Outcome.all [("the first launch", compareBy X.bits X.fmt specNew gotNew s!"{X.name}, the launch into a fresh output: {said}"),
          ("the next launch", compareBy X.bits X.fmt specNew gotAgain s!"{X.name}, the launch into a fresh output in one call: {said}")] with
    | .refuted w, _ | _, .refuted w => .refuted w
    | .error e, _ | _, .error e => .error e
    | _, _ => .holds s!"{X.name}, {m} values, {said}"

end

/-- The outcomes of several cases: the first refutation, else the first error, else `holds`. -/
def cases (os : List (String × Outcome)) : Outcome := Outcome.all os

end NumLeanNativeFalse
