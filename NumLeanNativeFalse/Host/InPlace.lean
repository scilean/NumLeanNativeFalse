import NumLeanNativeFalse.Host.Maps

/-!
# Launches that store into the buffer of an input

`Tensor.map`, `Kernel.runInPlace`, `runInPlaceArr`, `runAllInPlace` and the updates `axpy`, `scal`, `mul`, `gemv` launch into the
storage of an input (`Host.Jit.launchOneIn` for kernel objects that last, `launchOn`, `finish`). The caller proves `Kernel.InPlace`: a work item loads
from that buffer only what nobody stores, or its own element *before* it stores there. In the semantics a store of a small array is one
store: all its components are computed first.

* `in-place/components-complex`, `in-place/components-flat`: elements of two and three scalars whose later components load earlier ones. The
  text of a store (`Codegen.stmt`, the case `Stmt.store`) writes the components one after the other, so a later one loads what the launch
  has just stored;
* `in-place/lasting`: launches by kernel objects that last, which `Host.Jit.launchOneIn` serves;
* `in-place/two-outputs`: two buffers exchanged, each the storage of an output;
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

/-- A launch in place over `[n]` against the semantics, and what ran it. -/
def flatAgainst {Rt : {r : Rank} → Shape r → Type} [ROps R] [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R]
    [HasHostScalar R Rs] (X : Prec R) {out : Ty} (k : ElemKernel out) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (n : Nat)
    (j : Var k.sig.bufs .real) (h : k.toKernel.InPlace params (Ins.views k.sig.bufs ins) [n] j.idx (ins.get j).size) : Outcome :=
  let x := (ins.get j).tensor
  match ranAs k.toKernel params ins [n] x with
  | .error o => o
  | .ok said => match compareBy X.bits X.fmt (arr (k.toKernel.evalTensor params ins [n] x)) (arr (k.runFlatInPlace params ins [n] j h))
      s!"in place, {said}" with
    | .holds _ => .holds said
    | o => o

def componentsFlat [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R]
    [HasHostScalar R Rs] (X : Prec R) : List (String × Outcome) :=
  [1, 5, 1000, 50000].flatMap fun n =>
    let i2 : Ins R [.real] := (AnyBuf.ofTensor (marks X (2 * n)), ())
    let i3 : Ins R [.real] := (AnyBuf.ofTensor (marks X (3 * n)), ())
    let say (s : String) := s!"{X.name}, {n} elements, {s}"
    [(say "pairs exchanged through a local", flatAgainst X swapLocal () i2 n .here (swapLocal_inPlace _ _ _)),
     (say "pairs exchanged", flatAgainst X swapFlat () i2 n .here (swapFlat_inPlace _ _ _)),
     (say "triples rotated", flatAgainst X rotateFlat () i3 n .here (rotateFlat_inPlace _ _ _))]

/-- Every case that is refuted, shortly, and the first of them in full. -/
def componentsBoth (_ : Unit) : IO Outcome := do
  let os := componentsFlat p32 ++ componentsFlat p64
  let bad := os.filter (·.2 matches .refuted _)
  return match cases os with
    | .refuted w => .refuted s!"{bad.length} of {os.length} cases: {"; ".intercalate (bad.map (·.1))}. The first: {w}"
    | o => needsJit o

/-! ### The launch in one call of C

`Host.Jit.launchOneIn` serves the kernel objects that last, from the second launch on, when one thread runs the launch. -/

unsafe def storageImpl {α : Type} (t : @& α) : USize := ptrAddrUnsafe t

/-- The address of an object (a diagnostic, no value of the logic): whether a launch stored into its input. -/
@[implemented_by storageImpl, noinline]
opaque storage {α : Type} (t : @& α) : USize

/-- The address of the storage of the buffer `j`. A call, not inlined: the caller must hold no reference to the buffer afterwards, or the
launch copies it. -/
@[noinline] def storageOf [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R]
    {Γ : List Ty} (ins : Ins R Γ) (j : Var Γ .real) : USize := storage (ins.get j).tensor

/-- The entries of `t`, read after `a` is computed. -/
@[noinline] def arrAfter [ROps R] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] {m : Nat} (a : Array R) (t : R^[m]) : Array R :=
  if a.size == 1234567891 then #[] else arr t

/-- What the launches of one kernel did: how many, how many in one call of C, how many into the storage of the input. -/
structure Served where
  launches : Nat := 0
  short : Nat := 0
  stored : Nat := 0

/-- `shortIn` of the object `K` of the kernel of `k`. -/
def shortInOf [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R]
    [HasHostScalar R Rs] {out : Ty} (k : ElemKernel out) (K : Kernel) (hK : K = k.toKernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (j : Nat) : Bool :=
  shortIn (R := R) K (Env.cast (by rw [hK]) params) (Ins.cast (by rw [hK]) ins) gdims j

/-- **Six launches in place by one lasting kernel object**: three with the input held elsewhere, which must keep its contents, three with an
input that nothing else holds. `mk t` makes the operands (the same contents for every `t`). -/
@[noinline, nospecialize] def lastingIn [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
    [ArrayType Rs R] [HasHostScalar R Rs] (X : Prec R) {out : Ty} (k : ElemKernel out) (params : Env R k.sig.params)
    (mk : Nat → Ins R k.sig.bufs) (gdims : List Nat) (j : Var k.sig.bufs .real)
    (h : ∀ ins : Ins R k.sig.bufs, k.toKernel.InPlace params (Ins.views k.sig.bufs ins) gdims j.idx (ins.get j).size) :
    IO (Outcome × Served) := do
  let ⟨K, hK⟩ := lasting k.toKernel
  let ins0 := mk 0
  let before := arr (ins0.get j).tensor
  let spec := arr (k.toKernel.evalTensor params ins0 gdims (ins0.get j).tensor)
  let mut s : Served := {}
  let said ← match ranAs k.toKernel params ins0 gdims (ins0.get j).tensor with
    | .error o => return (o, s)
    | .ok said => pure said
  for t in [1, 2, 3] do
    let ins := mk t
    let got := arr (k.runFlatInPlace params ins gdims j (h ins) K hK)
    if let .refuted w := compareBy X.bits X.fmt spec got s!"launch {t}, the input held, {said}" then return (.refuted w, s)
    let left := arrAfter got (ins.get j).tensor
    if let .refuted w := compareBy X.bits X.fmt before left s!"launch {t}: the input that is held elsewhere changed" then return (.refuted w, s)
    s := { s with launches := s.launches + 1 }
  for t in [4, 5, 6] do
    let ins := mk t
    let place := storageOf ins j
    -- the length is that of `ins0`: to read it from `ins` after the launch would hold the input
    if e : (ins.get j).size = (ins0.get j).size then
      let r : R^[(ins0.get j).size] := e ▸ k.runFlatInPlace params ins gdims j (h ins) K hK
      if storage r == place then s := { s with stored := s.stored + 1 }
      if let .refuted w := compareBy X.bits X.fmt spec (arr r) s!"launch {t}, the input not held, {said}" then return (.refuted w, s)
      s := { s with launches := s.launches + 1 }
    else return (.error "the operands have different sizes", s)
  if shortInOf k K hK params (mk 7) gdims j.idx then s := { s with short := 1 }
  return (.holds said, s)

/-- An update that reads a second buffer, into either of the two. -/
def update : ElemKernel .real := kernel% (a : real) [x, y] => return a * x[gid] + y[gid]

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R]

theorem update_inPlace_x (params : Env R [.real]) (bufs : Bufs R [.real, .real]) (gdims : List Nat) (m : Nat) :
    update.toKernel.InPlace params bufs gdims 0 m := ElemKernel.Lemmas.inPlace_of_ownLoads update params bufs gdims .here m rfl
theorem update_inPlace_y (params : Env R [.real]) (bufs : Bufs R [.real, .real]) (gdims : List Nat) (m : Nat) :
    update.toKernel.InPlace params bufs gdims 1 m := ElemKernel.Lemmas.inPlace_of_ownLoads update params bufs gdims (.there .here) m rfl

end

def lastingAt [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R]
    [HasHostScalar R Rs] (X : Prec R) : IO (List (String × Outcome) × Served × Nat) := do
  let mut out := []
  let mut s : Served := {}
  let mut kernels := 0
  for n in [1, 5, 1000, 50000] do
    let two (t : Nat) : Ins R [.real, .real] :=
      (AnyBuf.ofTensor (marks X (n + t / 100)), (AnyBuf.ofTensor (marks X (n + t / 100) 1000), ()))
    let one (t : Nat) : Ins R [.real] := (AnyBuf.ofTensor (marks X (2 * n + t / 100)), ())
    let say (w : String) := s!"{X.name}, {n} elements, {w}"
    for (w, r) in [
        (say "pairs exchanged through a local", ← lastingIn X swapLocal () one [n] .here fun _ => swapLocal_inPlace _ _ _),
        (say "a x + y into x", ← lastingIn X update (X.ofFloat 1.5, ()) two [n] .here fun _ => update_inPlace_x _ _ _ _),
        (say "a x + y into y", ← lastingIn X update (X.ofFloat 1.5, ()) two [n] (.there .here) fun _ => update_inPlace_y _ _ _ _)] do
      out := out ++ [(w, r.1)]
      kernels := kernels + 1
      s := { launches := s.launches + r.2.launches, short := s.short + r.2.short, stored := s.stored + r.2.stored }
  return (out, s, kernels)

def lastingBoth (_ : Unit) : IO Outcome := do
  let (o32, s32, n32) ← lastingAt p32
  let (o64, s64, n64) ← lastingAt p64
  let short := s32.short + s64.short
  return match cases (o32 ++ o64) with
    | .holds d =>
      let say := s!"{d}; {s32.launches + s64.launches} launches by {n32 + n64} kernel objects, {short} of which launch in one call of C; \
        {s32.stored + s64.stored} launches stored into the input that nothing else held"
      if s32.stored + s64.stored == 0 && jitWorks () then .error s!"no launch stored into its input: {say}"
      else if short == 0 && jitWorks () then .error s!"no kernel object was launched in one call of C: {say}" else needsJit (.holds say)
    | o => o

/-! ### Two outputs exchanged in place -/

/-- The contents of `x` and `y` exchanged, with a fresh third output. -/
def exchange : Kernel := kernel% [x, y, z] -> [a, b, c] items 1 =>
  let p := x[gid]
  let q := y[gid]
  a[gid] := q
  b[gid] := p + z[gid]
  c[gid] := p * 2.0 - q

section

open NumLean.KernelLang.Prog.Lemmas

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

theorem exchange_steps (x y z : BufView R .real) (n g o m : Nat) (ho : o < 2) (dests : List Int) :
    exchange.body.InPlaceSteps (R := R) exchange.groupSize [n] () (x, y, z, ()) g o 1 o m dests := by
  simp only [exchange, Prog.InPlaceSteps]
  refine ⟨fun _ _ _ _ => by simp [Expr.zeroOf, Expr.Loads], fun _ _ _ _ => by simp [Expr.zeroOf, Expr.Loads],
    stepInPlace_of_loads _ _ _ _ _ _ _ _ _ _ fun δ sh ρ lid => ?_, trivial⟩
  obtain rfl | rfl : o = 0 ∨ o = 1 := by omega
  all_goals
    simp [Stmt.Loads, Expr.Loads, Expr.loadN, Stmt.writes, Stmt.eval, Expr.eval, Write.toOuts, Var.split,
      Write.outDestsAt, Write.scalarsAt, Var.idx]

/-- Every group stores its own entry of every output. -/
theorem exchange_outKeys (x y z : BufView R .real) (n g j : Nat) (hj : j < 3) :
    ((exchange.evalGroup (R := R) () (x, y, z, ()) [n] g).flatMap (Write.scalarsAt j)).map Prod.fst = [(g : Int)] := by
  unfold Kernel.evalGroup Kernel.initState Kernel.groupSize
  simp only [exchange, eval_seq, out_eval_letMut, eval_skip]
  rw [out_eval_step]
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  all_goals
    simp [Stmt.writes, Stmt.eval, Write.toOuts, Var.split, Write.scalarsAt, Expr.eval, stepCtx, Var.idx,
      List.finRange_succ, axesSize]

theorem exchange_stepsSafe (x y z : BufView R .real) (n g : Nat) :
    exchange.body.AllSteps (fun s => Stmt.StepSafe (R := R) 1 [n] () (x, y, z, ()) g s) := by
  simp only [exchange, Prog.AllSteps]
  exact ⟨stepSafe_of_noShared _ _ _ _ _ _ (by decide), trivial⟩

theorem exchange_independentAll (x y z : BufView R .real) (n m m' m'' : Nat) :
    exchange.IndependentAll (R := R) () (x, y, z, ()) [n] [m, m', m''] := by
  refine ⟨fun g _ => raceFree_of_allSteps _ _ _ _ _ _ (exchange_stepsSafe x y z n g) () _, fun j hj => ?_⟩
  have hj3 : j < 3 := by simpa using hj
  unfold Kernel.outStores Kernel.stores
  rw [List.flatMap_assoc]
  refine Stores.Lemmas.independent_flatMap _ _ List.nodup_range (fun g _ => ?_) (fun i _ i' _ a ha b hb _ hab => ?_)
  · unfold Stores.Independent
    refine List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) ?_
    rw [exchange_outKeys x y z n g j hj3]
    exact List.nodup_singleton _
  · have ha' : a.1 ∈ [(i : Int)] := exchange_outKeys x y z n i j hj3 ▸ List.mem_map_of_mem ha
    have hb' : b.1 ∈ [(i' : Int)] := exchange_outKeys x y z n i' j hj3 ▸ List.mem_map_of_mem hb
    simp only [List.mem_singleton] at ha' hb'
    omega

variable {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R]

/-- The first two outputs are the storages of `x` and `y`. -/
abbrev exchangeDecls (m : Nat) : List (OutDecl exchange.sig.bufs) := [.buf .here, .buf (.there .here), .fresh m]

theorem exchange_inPlaceAll {n m : Nat} (x y z : R^[n]) :
    exchange.InPlaceAll (R := R) () (AnyBuf.ofTensor x, AnyBuf.ofTensor y, AnyBuf.ofTensor z, ()) [n] (exchangeDecls m) :=
  ⟨⟨Kernel.Lemmas.inPlaceAt_of_steps exchange () _ [n] 0 1 0 _ fun g _ => exchange_steps _ _ _ n g 0 _ (by decide) _,
    Kernel.Lemmas.inPlaceAt_of_steps exchange () _ [n] 1 1 1 _ fun g _ => exchange_steps _ _ _ n g 1 _ (by decide) _, trivial⟩,
    by simp [OutDecl.bufIdxs, Var.idx]⟩

/-- The launch in place against the semantics of all three outputs; `x`, `y`, `z` may be one tensor, and keep their contents. -/
def exchangeOf [HasHostScalar R Rs] (X : Prec R) {n : Nat} (x y z : R^[n]) : Outcome :=
  let m := n + 3
  let init : R^[m] := vec m fun _ => X.ofFloat (-7)
  let ins : Ins R exchange.sig.bufs := (AnyBuf.ofTensor x, AnyBuf.ofTensor y, AnyBuf.ofTensor z, ())
  let outs : Outs R [n, n, m] := (x, y, init, ())
  let all (o : Outs R [n, n, m]) : Array R := arr o.1 ++ arr o.2.1 ++ arr o.2.2.1
  let spec := all (exchange.evalAll () ins [n] outs)
  let held := arr x ++ arr y ++ arr z
  match ranAllAs exchange () ins [n] outs with
  | .error o => o
  | .ok said =>
    let got := all (exchange.runAllInPlace () ins [n] (exchangeDecls m) (init, ()) (exchange_independentAll _ _ _ n n n m)
      (exchange_inPlaceAll x y z))
    let left := arrAfter got x ++ arrAfter got y ++ arrAfter got z
    match compareBy X.bits X.fmt spec got s!"two outputs in place, {said}", compareBy X.bits X.fmt held left "the inputs after the launch" with
    | .holds _, .holds _ => .holds said
    | .holds _, o | o, _ => o

end

def exchanges [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R]
    [HasHostScalar R Rs] (X : Prec R) : List (String × Outcome) :=
  [0, 1, 5, 1000, 50000].flatMap fun n =>
    let x := marks X n
    let y := marks X n 1000
    let z := marks X n 77
    let say (s : String) := s!"{X.name}, {n} entries, {s}"
    [(say "distinct", exchangeOf X x y z), (say "x is y", exchangeOf X x x z), (say "z is x", exchangeOf X x y x),
      (say "one tensor", exchangeOf X x x x)]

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
    (axis : Bool) (e : Nat) : Outcome × Bool :=
  let params := Env.cast hp (Operands.env c (Operands.ints (i 0) (i 1) (i 2) (i 3) (i 4) (i 5) (i 6) (i 7)) real N)
  let ins := Ins.cast hb (Operands.ins y x z own B)
  match ranAs k.toKernel params ins (Operands.grid axis e) y with
  | .error o => (o, false)
  | .ok said =>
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
  (compareBy X.bits X.fmt (arr spec) (arr got) s!"a launch on operands, {said}", ranC k.toKernel params ins (Operands.grid axis e) y)

end

/-- The integers of a launch: small, and at the edges of 32 and 64 bits and past them. -/
def intSets : List (List Int) :=
  let B : Int := 2 ^ 62
  [[1, 0, 1, 0, 0, 0, 0, 0], [-1, 9, 2, 1, -5, 3, -1, -2], [2, -1, -1, 4, 2 ^ 31, 2 ^ 31, 2 ^ 32, -2 ^ 31], [1, 0, 1, 0, B, 1, B, -B],
    [1, 0, 1, 0, 2 ^ 63 - 5, 1, 0, 0], [1, 0, 1, 0, 2 ^ 63, 0, 0, 0], [1, 0, 1, 0, 0, 0, 2 ^ 64, -2 ^ 64], [1, 0, 1, 0, -2 ^ 63, 0, -2 ^ 63, 2 ^ 63 - 1],
    [1, 2 ^ 33, 2 ^ 33, 1, 0, 0, 0, 0], [1, 0, 1, 0, -2 ^ 200, 0, 2 ^ 65 + 1, 2 ^ 64]]

def operands [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R]
    [HasHostScalar R Rs] (X : Prec R) (_ : Unit) : IO (Outcome × Nat × Nat) := do
  let ⟨K8, h8⟩ := lasting all8.toKernel
  let ⟨K2, h2⟩ := lasting two1.toKernel
  let mut count := 0
  let mut inC := 0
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
              let os := [
                (say "distinct operands", onOperands X all8 K8 h8 true 8 true 2 rfl rfl (fun _ => rfl) c i y x z axis e),
                (say "x is y", onOperands X all8 K8 h8 true 8 true 2 rfl rfl (fun _ => rfl) c i y y z axis e),
                (say "x and z are y", onOperands X all8 K8 h8 true 8 true 2 rfl rfl (fun _ => rfl) c i y y y axis e),
                (say "x is y, which is only stored", onOperands X two1 K2 h2 false 2 false 1 rfl rfl nofun c i y y z axis e)]
              let o := cases (os.map fun (w, o, _) => (w, o))
              unless o matches .holds _ do return (o, count, inC)
              count := count + os.length
              inC := inC + (os.filter (·.2.2)).length
  return (.holds "", count, inC)

def operandsBoth (_ : Unit) : IO Outcome := do
  let (o32, n32, c32) ← operands p32 ()
  let (o64, n64, c64) ← operands p64 ()
  return match cases [("Float32", o32), ("Float64", o64)] with
    | .holds _ =>
      if c32 + c64 == 0 then .skipped s!"no launch ran C (no JIT): {n32 + n64} launches by the semantics"
      else .holds s!"{n32 + n64} launches, {c32 + c64} ran C, the others the semantics (integers past 64 bits)"
    | o => o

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
    componentsBoth
    (certified := some "Certified.InPlaceStore"),
  mk here% "in-place/lasting" (some ``Kernel.Lemmas.runInPlace_eq) (target% Host.Jit.launchWith)
    "ElemKernel.runFlatInPlace by kernel objects that last, six launches each, so that those after the first are one call of C \
    (Host.Jit.launchOneIn) below the size where a team runs: pairs exchanged through a local, a x + y into x and into y, at 1, 5, 1000 and \
    50000 elements, with the input held elsewhere (it must keep its contents) and with an input that nothing else holds, against the semantics."
    lastingBoth,
  mk here% "in-place/two-outputs" (some ``Kernel.Lemmas.runAllInPlace_eq) (target% Host.Jit.launchWith)
    "Kernel.runAllInPlace of a kernel that exchanges the contents of two buffers, each the storage of an output, with a third output of its \
    own: distinct inputs, x also as y, x also as z, one tensor as all three, at 0 to 50000 entries, against the semantics; every input \
    keeps its contents." (fun _ => return needsJit (cases (exchanges p32 ++ exchanges p64))),
  mk here% "in-place/operands" none (target% Host.Jit.launchOperandsWith)
    "KernelOps.launchOperands of a kernel with a real, eight integers and three buffers, and of one that only stores, by kernel objects that \
    last (so that the launches after the first are one call of C, Host.Jit.launchOn): distinct operands, the output also as x, \
    as x and z, integers at the edges of 32 and 64 bits and past them, grids shorter and longer than the output, against the semantics."
    operandsBoth]

end NumLeanNativeFalse.InPlace
