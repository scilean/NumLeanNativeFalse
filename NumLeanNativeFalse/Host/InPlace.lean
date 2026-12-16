import NumLeanNativeFalse.Host.Maps

/-!
# Launches that store into the buffer of an input

`Tensor.map`, `Kernel.runInPlace`, `runInPlaceArr`, `runAllInPlace` and the updates `axpy`, `scal`, `mul`, `gemv` launch into the
storage of an input (`Host.Jit.launchOneIn`, `launchOn`, `finish`). The caller proves `Kernel.InPlace`: a work item loads
from that buffer only what nobody stores, or its own element *before* it stores there. In the semantics a store of a small array is one
store: all its components are computed first.

* `in-place/components-complex`, `in-place/components-flat`: elements of two and three scalars whose later components load earlier ones. The
  text of a store (`Codegen.stmt`, the case `Stmt.store`) writes the components one after the other, so a later one loads what the launch
  has just stored;
* `in-place/operands`: launches on operands (`KernelOps.launchOperands`) of one kernel with eight integers and three buffers: the operands
  distinct and the same tensor, integers at the edges of 32 and 64 bits, grids longer and shorter than the output.
-/

namespace NumLeanNativeFalse.InPlace

open NumLean NumLean.Tensor NumLean.KernelLang NumLeanNativeFalse.Maps

/-! ### Elements of several scalars -/

/-- The parts of every entry exchanged. -/
def swap64 {n : Nat} (x : Complex64^[n]) : Complex64^[n] := x.map fun z => RCOps.make (RCOps.im z) (RCOps.re z)
def swap32 {n : Nat} (x : Complex32^[n]) : Complex32^[n] := x.map fun z => RCOps.make (RCOps.im z) (RCOps.re z)
/-- The modulus and the real part: the second part loads what the first one stored. -/
def modRe64 {n : Nat} (x : Complex64^[n]) : Complex64^[n] := x.map fun z => RCOps.make (RCOps.cabs z) (RCOps.re z)
def modRe32 {n : Nat} (x : Complex32^[n]) : Complex32^[n] := x.map fun z => RCOps.make (RCOps.cabs z) (RCOps.re z)

/-- Entries without a NaN, so that the result is easy to read. -/
def small64 (n : Nat) : Complex64^[n] := Tensor.ofFn fun i => ⟨i.val.toFloat + 1, 0.5⟩
def small32 (n : Nat) : Complex32^[n] := Tensor.ofFn fun i => ⟨i.val.toFloat32 + 1, 0.5⟩

/-- The first entry that differs, with the three values. -/
def first64 {n : Nat} (what : String) (x got want : Complex64^[n]) : List String :=
  let at_ (t : Complex64^[n]) (i : Nat) : String := let z := t.data.getD i ⟨0, 0⟩; s!"({z.re}, {z.im})"
  match sameC64 got want with
  | [] => []
  | i :: is => [s!"{what}: {is.length + 1} of {n} entries differ; entry {i} of x is {at_ x i}, the map gives {at_ got i}, the function {at_ want i}"]

def first32 {n : Nat} (what : String) (x got want : Complex32^[n]) : List String :=
  let at_ (t : Complex32^[n]) (i : Nat) : String := let z := t.data.getD i ⟨0, 0⟩; s!"({z.re}, {z.im})"
  match sameC32 got want with
  | [] => []
  | i :: is => [s!"{what}: {is.length + 1} of {n} entries differ; entry {i} of x is {at_ x i}, the map gives {at_ got i}, the function {at_ want i}"]

def componentsComplex (_ : Unit) : IO Outcome := do
  let mut out : List String := []
  for n in [1, 300, 1000, 30000] do
    let x := small64 n
    let y := small32 n
    out := out ++
      first64 "make (im z) (re z), Complex64" x (swap64 x) (Tensor.ofFn fun i => RCOps.make (RCOps.im x[i]) (RCOps.re x[i])) ++
      first64 "make |z| (re z), Complex64" x (modRe64 x) (Tensor.ofFn fun i => RCOps.make (RCOps.cabs x[i]) (RCOps.re x[i])) ++
      first32 "make (im z) (re z), Complex32" y (swap32 y) (Tensor.ofFn fun i => RCOps.make (RCOps.im y[i]) (RCOps.re y[i])) ++
      first32 "make |z| (re z), Complex32" y (modRe32 y) (Tensor.ofFn fun i => RCOps.make (RCOps.cabs y[i]) (RCOps.re y[i]))
  return if out.isEmpty then .holds "4 maps of 1, 300, 1000, 30000 entries" else .refuted ("; ".intercalate (out.take 2))

/-- Pairs exchanged, in a flat buffer. -/
def swapFlat : ElemKernel (.vec 2) := kernel% [x] : real[2] => return vec(x[2 * gid + 1], x[2 * gid + 0])

/-- Triples rotated, in a flat buffer. -/
def rotateFlat : ElemKernel (.vec 3) := kernel% [x] : real[3] => return vec(x[3 * gid + 1], x[3 * gid + 2], x[3 * gid + 0])

/-- The pairs exchanged through a local: the loads are before the stores. -/
def swapLocal : ElemKernel (.vec 2) := kernel% [x] : real[2] =>
  let u := x[2 * gid + 0]
  let v := x[2 * gid + 1]
  return vec(v, u)

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R]

theorem swapFlat_inPlace (bufs : Bufs R [.real]) (gdims : List Nat) (m : Nat) : swapFlat.toKernel.InPlace () bufs gdims 0 m :=
  ElemKernel.Lemmas.inPlace_of_ownLoads swapFlat () bufs gdims .here m rfl
theorem rotateFlat_inPlace (bufs : Bufs R [.real]) (gdims : List Nat) (m : Nat) : rotateFlat.toKernel.InPlace () bufs gdims 0 m :=
  ElemKernel.Lemmas.inPlace_of_ownLoads rotateFlat () bufs gdims .here m rfl
theorem swapLocal_inPlace (bufs : Bufs R [.real]) (gdims : List Nat) (m : Nat) : swapLocal.toKernel.InPlace () bufs gdims 0 m :=
  ElemKernel.Lemmas.inPlace_of_ownLoads swapLocal () bufs gdims .here m rfl

end

def componentsFlat [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R]
    [HasHostScalar R Rs] (X : Prec R) : Outcome :=
  cases <| [1, 5, 1000, 50000].flatMap fun n =>
    let x2 := marks X (2 * n)
    let x3 := marks X (3 * n)
    let i2 : Ins R [.real] := (AnyBuf.ofTensor x2, ())
    let i3 : Ins R [.real] := (AnyBuf.ofTensor x3, ())
    let say (s : String) := s!"{X.name}, {n} elements, {s}"
    [(say "pairs exchanged through a local", compareBy X.bits X.fmt (arr (swapLocal.toKernel.evalTensor () i2 [n] x2))
        (arr (swapLocal.runFlatInPlace () i2 [n] .here (swapLocal_inPlace _ _ _))) "in place"),
     (say "pairs exchanged", compareBy X.bits X.fmt (arr (swapFlat.toKernel.evalTensor () i2 [n] x2))
        (arr (swapFlat.runFlatInPlace () i2 [n] .here (swapFlat_inPlace _ _ _))) "in place"),
     (say "triples rotated", compareBy X.bits X.fmt (arr (rotateFlat.toKernel.evalTensor () i3 [n] x3))
        (arr (rotateFlat.runFlatInPlace () i3 [n] .here (rotateFlat_inPlace _ _ _))) "in place")]

/-! ### Launches on operands -/

/-- Every operand that a launch on operands can have: the real, eight integers, the output as an input and two more. -/
def all8 : ElemKernel .real := kernel% (a : real) (i0 i1 i2 i3 i4 i5 i6 i7 : int) [y, x, z] =>
  return a * y[gid] + x[gid * i0 + i1] - z[gid * i2 + i3] + real((i4 + i5 * gid) % 1000) + real(i6 % 7 + i7 % 11)
    + real(len(x) + len(z) - len(y))

/-- Two integers, one buffer, the output only stored. -/
def two1 : ElemKernel .real := kernel% (i0 i1 : int) [x] => return x[i0 * gid + i1] * 2.0

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R]
  [HasHostScalar R Rs]

/-- A launch on operands by the kernel object `K` (`lasting`), against the semantics. -/
def onOperands (X : Prec R) (k : ElemKernel .real) (K : Kernel) (hK : K = k.toKernel) (real : Bool) (N : Nat) (own : Bool) (B : Nat)
    (hp : Operands.params real N = k.sig.params) (hb : Operands.bufs own B = k.sig.bufs)
    (hown : own = true → k.body.ownLoads 0 1 = true) (c : R) (i : Nat → Int) {m n p : Nat} (y : R^[m]) (x : R^[n]) (z : R^[p])
    (axis : Bool) (e : Nat) : Outcome :=
  let spec := k.toKernel.evalTensorAt (Env.cast hp (Operands.env c (Operands.ints (i 0) (i 1) (i 2) (i 3) (i 4) (i 5) (i 6) (i 7)) real N))
    (Ins.cast hb (Operands.ins y x z own B)) (Operands.grid axis e) 0 y
  let got := (KernelOps.launchOperands (R := R) (Rs := Rs) (Rt := Rt) K real N own B (by subst hK; exact hp) (by subst hK; exact hb) c
    (i 0) (i 1) (i 2) (i 3) (i 4) (i 5) (i 6) (i 7) y x z axis e
    (by subst hK; exact ElemKernel.Lemmas.independent_toKernel k _ _ _ _)
    (by
      intro h
      subst hK
      subst h
      have hv : ∃ v : Var k.sig.bufs .real, v.idx = 0 := by rw [← hb]; exact ⟨.here, rfl⟩
      obtain ⟨v, hv⟩ := hv
      have := ElemKernel.Lemmas.inPlace_of_ownLoads k
        (Env.cast hp (Operands.env c (Operands.ints (i 0) (i 1) (i 2) (i 3) (i 4) (i 5) (i 6) (i 7)) real N))
        (Ins.views _ (Ins.cast hb (Operands.ins y x z true B))) (Operands.grid axis e) v m (by rw [hv]; exact hown rfl)
      rw [hv] at this
      exact this)).val
  compareBy X.bits X.fmt (arr spec) (arr got) "a launch on operands"

end

/-- The integers of a launch: small, and at the edges of 32 and 64 bits and past them. -/
def intSets : List (List Int) :=
  let B : Int := 2 ^ 62
  [[1, 0, 1, 0, 0, 0, 0, 0], [-1, 9, 2, 1, -5, 3, -1, -2], [2, -1, -1, 4, 2 ^ 31, 2 ^ 31, 2 ^ 32, -2 ^ 31], [1, 0, 1, 0, B, 1, B, -B],
    [1, 0, 1, 0, 2 ^ 63 - 5, 1, 0, 0], [1, 0, 1, 0, 2 ^ 63, 0, 0, 0], [1, 0, 1, 0, 0, 0, 2 ^ 64, -2 ^ 64], [1, 0, 1, 0, -2 ^ 63, 0, -2 ^ 63, 2 ^ 63 - 1],
    [1, 2 ^ 33, 2 ^ 33, 1, 0, 0, 0, 0], [1, 0, 1, 0, -2 ^ 200, 0, 2 ^ 65 + 1, 2 ^ 64]]

def operands [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R]
    [HasHostScalar R Rs] (X : Prec R) (_ : Unit) : IO (Outcome × Nat) := do
  let ⟨K8, h8⟩ := lasting all8.toKernel
  let ⟨K2, h2⟩ := lasting two1.toKernel
  let mut count := 0
  for round in [0, 1] do
    for m in [0, 1, 10, 700] do
      for is in intSets do
        for c in [1.5, -0.0, 0.0 / 0.0] do
          for e in [m, 0, m / 2, m + 3] do
            for axis in [true, false] do
              let i := fun j => is.getD j 0
              let y := marks X m round
              let x := vec m fun j => X.ofFloat (0.25 * j.toFloat)
              let z := vec 7 fun j => X.ofFloat (100.0 * j.toFloat)
              let c := X.ofFloat c
              let say (s : String) := s!"{X.name}, {m} scalars, {e} work items ({axis}), integers {is}, {s}"
              let o := cases [
                (say "distinct operands", onOperands X all8 K8 h8 true 8 true 2 rfl rfl (fun _ => rfl) c i y x z axis e),
                (say "x is y", onOperands X all8 K8 h8 true 8 true 2 rfl rfl (fun _ => rfl) c i y y z axis e),
                (say "x and z are y", onOperands X all8 K8 h8 true 8 true 2 rfl rfl (fun _ => rfl) c i y y y axis e),
                (say "x is y, which is only stored", onOperands X two1 K2 h2 false 2 false 1 rfl rfl nofun c i y y z axis e)]
              unless o matches .holds _ do return (o, count)
              count := count + 4
  return (.holds s!"{X.name}: {count} launches", count)

def operandsBoth (_ : Unit) : IO Outcome := do
  return cases [("Float32", (← operands p32 ()).1), ("Float64", (← operands p64 ()).1)]

def mk (loc name : String) (breaks : Option Lean.Name) (target : Target) (doc : String) (run : Unit → IO Outcome)
    (certified : Option String := none) : Test :=
  { name, target, breaks, layer := .plumbing, gap := Gaps.inPlaceLaunch, doc, run, loc, certified }

def tests : List Test := [
  mk here% "in-place/components-complex" (some ``Tensor.Lemmas.map_eq_ofFn) (target% Host.Jit.launchWith)
    "x.map fun z => make (im z) (re z) and make |z| (re z) at Complex64 and Complex32, against Tensor.ofFn of the same function. From \
    KernelOps.loopBelow entries on the map is one launch into the storage of x; the second part of an entry loads the first one, which the \
    launch has already stored. No NaN, no rounding, no setting." componentsComplex
    (certified := some "Certified.InPlaceMap"),
  mk here% "in-place/components-flat" (some ``Kernel.Lemmas.runInPlace_eq) (target% Host.Jit.launchWith)
    "ElemKernel.runFlatInPlace of kernels of pairs and triples that permute their element in a buffer of reals, at 1, 5, 1000 and 50000 \
    elements, with the proof of Kernel.InPlace that the library gives (ElemKernel.Lemmas.inPlace_of_ownLoads), against the semantics."
    (fun _ => return cases [("Float32", componentsFlat p32), ("Float64", componentsFlat p64)])
    (certified := some "Certified.InPlaceStore"),
  mk here% "in-place/operands" none (target% Host.Jit.launchOperandsWith)
    "KernelOps.launchOperands of a kernel with a real, eight integers and three buffers, and of one that only stores, by kernel objects that \
    last (so that the launches after the first are one call of C, Host.Jit.launchOn): distinct operands, the output also as x, \
    as x and z, integers at the edges of 32 and 64 bits and past them, grids shorter and longer than the output, against the semantics."
    operandsBoth]

end NumLeanNativeFalse.InPlace
