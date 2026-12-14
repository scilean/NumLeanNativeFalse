import NumLeanNativeFalse.Gaps

/-!
# A launch of compiled code against its specification

`Host.Compiled.trustedCall` is the trusted declaration of the host backend: logically `Kernel.evalTensorAt`, the
reference semantics of one output of a launch; at run time one call of the C that `@[kernel_extern]` generated.
`launch` runs a launch both ways and compares every scalar bit for bit: the launch as a user calls it
(`Host.Compiled.runAt`, whose verdict picks the code), and every other compiled code that is valid for the launch
(`Host.Compiled.trustedCallOfLaunch`: 32-bit and 64-bit integers, with and without bounds tests when the launch allows it),
and the code that the JIT compiles from the same kernel when the program runs (`jitRun`).
The specification is computed by the interpreter of the semantics, in compiled Lean.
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
  | .i32 => "32-bit integers, bounds tests" | .i32In => "32-bit integers, no bounds tests"
  | .i64 => "64-bit integers, bounds tests" | .i64In => "64-bit integers, no bounds tests"
  | .semantics => "the semantics (no C)"

/-- Every compiled code valid for a launch whose test gave `v`. -/
def variants (v : Host.Verdict) : List Host.Verdict :=
  match v with
  | .i32 => [.i32, .i64] | .i32In => [.i32, .i32In, .i64, .i64In]
  | .i64 => [.i64] | .i64In => [.i64, .i64In] | .semantics => []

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

/-- The verdict of the test of a launch: which compiled code it allows. -/
def verdict {k : Kernel} (c : Host.Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (o m : Nat) : Host.Verdict :=
  match k, c, params, ins with
  | _, ⟨c, rfl⟩, params, ins => c.test params ins gdims o m

/-- What the JIT has for a launch. -/
inductive JitRun (α : Type) where
  /-- The result of its code. -/
  | code (t : α)
  /-- Its test of the launch says that no compiled code may run. -/
  | semantics
  /-- It has no code for the kernel. -/
  | absent

/-- **The same launch by the JIT** (`Host.Jit.Prepared.launch` at the certificate of the scalar): the text of the kernel compiled
when the program runs. With `proved`, the caller gives the proof that every call of a primitive satisfies its precondition. -/
def jitRun [TensorKernelOps Rs R] (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (o : Nat) {m : Nat} (init : Tensor R (Fin m)) (proved : Bool := false)
    (hp : proved = true → k.CallsPre params (Ins.views k.sig.bufs ins) gdims := by exact nofun) : JitRun (Tensor R (Fin m)) :=
  match TensorKernelOps.hostScalar (Ks := Rs) (K := R) with
  | none => .absent
  | some hs =>
    let c := Host.Jit.Prepared.ofKernelMemo k
    if c.test params ins gdims o m proved = .semantics then .semantics
    else if Host.Jit.kernelServed hs k then
      .code (c.launch hs params ins gdims o c.kern.sig.bufs.length init (fun h => absurd (by rw [c.kern_eq]) h) proved hp 1
        (absurd · (Nat.lt_irrefl 1)))
    else .absent

end

/-- A kernel that the JIT has code for wherever it compiles at all. -/
def plainKernel : ElemKernel .real := kernel% [x] => return x[gid] + x[gid]

/-- The JIT works in this process: it is on and has a C compiler. -/
def jitWorks (_ : Unit) : Bool :=
  match TensorKernelOps.hostScalar (Ks := Buffer Float) (K := Float) with
  | none => false
  | some hs => Host.Jit.kernelServed hs plainKernel.toKernel

/-- The launch of the JIT as a case of a test, and what to say of it. A kernel that has compiled code (`compiled`) and none of the JIT,
in a process where the JIT compiles others, is an error: the launch would otherwise pass without the JIT, silently. -/
def jitCase {α : Type} (r : JitRun α) (compiled : Bool)
    (cmp : String → α → Outcome) : List (String × Outcome) × String :=
  match r with
  | .code t => ([("the JIT", cmp "the code of the JIT" t)], ", the JIT")
  | .semantics => if compiled then ([("the JIT", .error "the JIT sends to the semantics a launch that has compiled code")], "") else ([], "")
  | .absent => if compiled && jitWorks () then ([("the JIT", .error "the JIT has no code for this kernel")], "") else ([], ", no JIT")

section

variable {R Rs : Type} {Rt : {r : Rank} → Shape r → Type} [ROps R] [SmallTensorOps R Rt]
  [HasDefaultFlatRepr R Rs] [ArrayType Rs R]

/-- **One launch of compiled code against its specification**, every compiled code valid for it, and the JIT's. -/
def launch [TensorKernelOps Rs R] (X : Prec R) {k : Kernel} (c : Host.Code k R) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m)) (o : Nat := 0) : Outcome :=
  match k, c, params, ins with
  | _, ⟨c, rfl⟩, params, ins =>
    let spec := arr (c.k.evalTensorAt params ins gdims o init)
    let v := c.test params ins gdims o m
    let cmp (what : String) (got : Tensor R (Fin m)) : Outcome :=
      compareBy X.bits X.fmt spec (arr got) s!"{X.name}, {what}"
    let first := cmp s!"the launch: {verdictName v.to64}" (c.runAt params ins gdims o init)
    let rest := if h : v.to64 = .semantics then [] else
      have hp := Host.Compiled.Lemmas.callsPre_of_test c params ins gdims o m h
      (variants v).map fun v' => (verdictName v', cmp s!"the code with {verdictName v'}"
        (c.trustedCallOfLaunch v' o c.noAlias params ins gdims init hp))
    let (jit, said) := jitCase (jitRun c.k params ins gdims o init) (v.to64 != .semantics) cmp
    match first, Outcome.all (rest ++ jit) with
    | .refuted w, _ => .refuted w
    | _, .refuted w => .refuted w
    | _, .error e => .error e
    | _, _ => .holds s!"{X.name}, {m} values, {verdictName v} and {rest.length} compiled codes{said}"

end

/-- The outcomes of several cases: the first refutation, else the first error, else `holds`. -/
def cases (os : List (String × Outcome)) : Outcome := Outcome.all os

end NumLeanNativeFalse
