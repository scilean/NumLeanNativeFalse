import NumLeanNativeFalse.Host.Powers
import NumLeanNativeFalse.Host.LibOps
import NumLeanNativeFalse.Host.Tuning

/-!
# The rest of NumLean's trusted run-time code

NumLean lists what it trusts in `docs/TRUSTED.md`. The groups with no test elsewhere are here. A definition whose compiled code is
another one (`@[implemented_by]`, `@[extern]`) is compared with **a copy of its logical body**, which a theorem by `rfl` ties to it (`…_eq`
below), on values that a test with ordinary numbers does not see: NaN, infinities, signed zeros, subnormal numbers.

* `trusted/rounding`, `trusted/fma`, `trusted/literals`: the scalars;
* `trusted/adaptive-float`: the loops of `AdaptiveFloat`;
* `trusted/strided-loops`: the generic loops of a tensor algebra, along strides, offsets, transposed and broadcast axes, empty axes;
* `trusted/view-extract`, `trusted/read-block`, `trusted/small-tensor`, `trusted/real-inner`: reads and writes of blocks;
* `trusted/floor-in`, `trusted/is-inf`: the library primitives with a precondition, and `isInf`;
* `trusted/semantics-stop`: a launch without compiled code stops the program;
* `trusted/pool`: concurrent launches, each with a team of threads, give the bits of a serial run.
-/

namespace NumLeanNativeFalse.Trusted

open NumLean NumLean.KernelLang NumLean.KernelLang.Lib NumLean.Tensor NumLeanNativeFalse.Printed NumLeanNativeFalse.Powers

/-! ### Scalars -/

def floor64 (x : Float) : Float :=
  IEEEBinary.ofUnpacked₁ Float64.unpack Float64.pack (Float.Model.UnpackedFloat.floorToIntegral .binary64) x
def ceil64 (x : Float) : Float :=
  IEEEBinary.ofUnpacked₁ Float64.unpack Float64.pack (Float.Model.UnpackedFloat.ceilToIntegral .binary64) x
def round64 (x : Float) : Float :=
  IEEEBinary.ofUnpacked₁ Float64.unpack Float64.pack (Float.Model.UnpackedFloat.roundToIntegral .binary64) x
def floor32 (x : Float32) : Float32 :=
  IEEEBinary.ofUnpacked₁ Float32.unpack Float32.pack (Float.Model.UnpackedFloat.floorToIntegral .binary32) x
def ceil32 (x : Float32) : Float32 :=
  IEEEBinary.ofUnpacked₁ Float32.unpack Float32.pack (Float.Model.UnpackedFloat.ceilToIntegral .binary32) x
def round32 (x : Float32) : Float32 :=
  IEEEBinary.ofUnpacked₁ Float32.unpack Float32.pack (Float.Model.UnpackedFloat.roundToIntegral .binary32) x

theorem floor64_eq : floor64 = Float64.exactFloor := rfl
theorem ceil64_eq : ceil64 = Float64.exactCeil := rfl
theorem round64_eq : round64 = Float64.exactRound := rfl
theorem floor32_eq : floor32 = Float32.exactFloor := rfl
theorem ceil32_eq : ceil32 = Float32.exactCeil := rfl
theorem round32_eq : round32 = Float32.exactRound := rfl

/-- Ties, their neighbours, and where the spacing of the floats passes one half and one. -/
def ties64 (_ : Unit) : Array Float := Id.run do
  let mut a := #[]
  for k in [0, 1, 2, 3, 1023, 2 ^ 22, 2 ^ 23, 2 ^ 51, 2 ^ 52 - 1, 2 ^ 52, 2 ^ 53] do
    let v := (Float.ofNat (2 * k + 1)) / 2
    for b in [v.toBits - 1, v.toBits, v.toBits + 1] do a := a.push (Float.ofBits b) |>.push (-(Float.ofBits b))
  return a

def ties32 (_ : Unit) : Array Float32 := Id.run do
  let mut a := #[]
  for k in [0, 1, 2, 3, 1023, 2 ^ 21, 2 ^ 22 - 1, 2 ^ 22, 2 ^ 23 - 1, 2 ^ 23] do
    let v := (Float32.ofNat (2 * k + 1)) / 2
    for b in [v.toBits - 1, v.toBits, v.toBits + 1] do a := a.push (Float32.ofBits b) |>.push (-(Float32.ofBits b))
  return a

def rounding (_ : Unit) : IO Outcome := do
  let x ← hide (ties64 () ++ arr (floats64 8192 3))
  let y ← hide (ties32 () ++ arr (floats32 8192 3))
  return cases [("floor, Float64", compare64 (x.map floor64) (x.map Float64.exactFloor)),
    ("ceil, Float64", compare64 (x.map ceil64) (x.map Float64.exactCeil)),
    ("round, Float64", compare64 (x.map round64) (x.map Float64.exactRound)),
    ("floor, Float32", compare32 (y.map floor32) (y.map Float32.exactFloor)),
    ("ceil, Float32", compare32 (y.map ceil32) (y.map Float32.exactCeil)),
    ("round, Float32", compare32 (y.map round32) (y.map Float32.exactRound))]

/-- The logical bodies of core's `fma`. -/
def fma64 (a b c : Float) : Float := Float.ofModel (Float.Model.fma a.toModel b.toModel c.toModel)
def fma32 (a b c : Float32) : Float32 := Float32.ofModel (Float32.Model.fma a.toModel b.toModel c.toModel)
theorem fma64_eq : fma64 = Float.fma := rfl
theorem fma32_eq : fma32 = Float32.fma := rfl

def fmas (_ : Unit) : IO Outcome := do
  let n := 8192
  let x ← hide (floats64 n 5)
  let y ← hide (floats64 n 6)
  let z ← hide (floats64 n 7)
  let x' ← hide (floats32 n 5)
  let y' ← hide (floats32 n 6)
  let z' ← hide (floats32 n 7)
  let ix := (List.finRange n).toArray
  return cases [
    ("Float64", compare64 (ix.map fun i => fma64 x[i] y[i] z[i]) (ix.map fun i => Float.fma x[i] y[i] z[i])),
    ("Float64, the product cancelled", compare64 (ix.map fun i => fma64 x[i] y[i] (-(x[i] * y[i])))
      (ix.map fun i => Float.fma x[i] y[i] (-(x[i] * y[i])))),
    ("Float32", compare32 (ix.map fun i => fma32 x'[i] y'[i] z'[i]) (ix.map fun i => Float32.fma x'[i] y'[i] z'[i])),
    ("Float32, the product cancelled", compare32 (ix.map fun i => fma32 x'[i] y'[i] (-(x'[i] * y'[i])))
      (ix.map fun i => Float32.fma x'[i] y'[i] (-(x'[i] * y'[i]))))]

/-- Decimal numbers on both sides of the bounds of the fast paths, as the compiler does not know them. -/
def literals (_ : Unit) : IO Outcome := do
  let ms ← hide [0, 1, 3, 2 ^ 22, 2 ^ 23 - 1, 2 ^ 23, 2 ^ 23 + 1, 2 ^ 24 - 1, 2 ^ 24 + 1, 2 ^ 31, 2 ^ 32 + 1, 2 ^ 52 + 1, 2 ^ 53 - 1, 2 ^ 53,
    2 ^ 53 + 1, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 + 1, 10 ^ 30 + 1, 8388609 * 2 ^ 80 + 1]
  let es ← hide [0, 1, 9, 10, 11, 21, 22, 23, 24, 37, 38, 39, 45, 46, 308, 309, 323, 324, 400, 2 ^ 31, 2 ^ 64 + 3]
  let mut a := #[]; let mut b := #[]; let mut c := #[]; let mut d := #[]
  for m in ms do
    a := a.push (FastLiterals.floatOfNatSlow m); b := b.push (FastLiterals.floatOfNatFast m)
    c := c.push (FastLiterals.float32OfNatSlow m); d := d.push (FastLiterals.float32OfNatFast m)
    for e in es do
      for s in [true, false] do
        -- `10 ^ e` itself is computed for a positive exponent
        if s || e ≤ 400 then
          a := a.push (FastLiterals.floatOfScientificSlow m s e); b := b.push (FastLiterals.floatOfScientificFast m s e)
          c := c.push (FastLiterals.float32OfScientificSlow m s e); d := d.push (FastLiterals.float32OfScientificFast m s e)
  return cases [("Float64", compare64 a b), ("Float32", compare32 c d)]

/-! ### Expansions -/

/-- The logical body of `AdaptiveFloat.grow`, and the list model that it is proved to compute. -/
def grows (_ : Unit) : IO Outcome := do
  let x ← hide (arr (floats64 600 9))
  let y ← hide (arr (floats32 600 9))
  let mut e : AdaptiveFloat Float := AdaptiveFloat.empty
  let mut l : List Float := []
  let mut f : AdaptiveFloat Float32 := AdaptiveFloat.empty
  let mut k : List Float32 := []
  for i in [0:600] do
    if i % 40 == 0 then e := AdaptiveFloat.empty; l := []; f := AdaptiveFloat.empty; k := []
    e := e.grow x[i]!; l := AdaptiveFloat.growList x[i]! l
    f := f.grow y[i]!; k := AdaptiveFloat.growList y[i]! k
    let folded := e.foldComps (fun (r : Array Float) v => r.push v) #[]
    let folded' := f.foldComps (fun (r : Array Float32) v => r.push v) #[]
    for o in [compare64 l.toArray e.comps.toArray, compare64 l.toArray folded, compare32 k.toArray f.comps.toArray,
        compare32 k.toArray folded'] do
      if let .refuted w := o then return .refuted s!"after {i} numbers: {w}"
  return .holds "600 numbers added to expansions at each precision, the components and their fold"

/-! ### The generic loops -/

section Loops

variable {Ks K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [RingOps K] [Star K]

/-- `i ↦ off + i * inc`. -/
abbrev line (len n off inc : Nat) (h : off + len * inc ≤ n ∧ inc ≠ 0) : Layout h(len) h(n) := FinHTupleMap.strided1D off inc h

theorem injective_line {len n off inc : Nat} (h : off + len * inc ≤ n ∧ inc ≠ 0) : (line len n off inc h).Injective :=
  FinHTupleMap.Lemmas.injective_strided1D off inc h

/-- Every loop of the generic algebra over one shape against its `Vector` definition: a source, a second source and an injective
destination. -/
def loops (key : K → List UInt64) {r : Rank} {shape : Shape r} {nx nb ny : Nat} (x : Tensor K (Fin nx)) (xmap : Layout shape h(nx))
    (b : Tensor K (Fin nb)) (bmap : Layout shape h(nb)) (y : Tensor K (Fin ny)) (ymap : Layout shape h(ny)) (hy : ymap.Injective)
    (a : K) : List (String × Outcome) :=
  let cmp (v : Array K) (w : Array K) : Outcome := compareBy key (fun k => toString (key k)) v w
  let t {n : Nat} (v : Vector K n) (w : Tensor K (Fin n)) : Outcome := cmp v.toArray w.toVector.toArray
  [("sum", cmp #[Vector.tensorSum x.toVector xmap] #[ArrayType.tensorSum (Ks := Ks) x xmap]),
   ("dot", cmp #[Vector.tensorDot x.toVector xmap y.toVector ymap] #[ArrayType.tensorDot (Ks := Ks) x xmap y ymap]),
   ("dot, second source", cmp #[Vector.tensorDot b.toVector bmap y.toVector ymap] #[ArrayType.tensorDot (Ks := Ks) b bmap y ymap]),
   ("axpy", t (Vector.tensorAxpy a x.toVector xmap y.toVector ymap hy) (ArrayType.tensorAxpy (Ks := Ks) a x xmap y ymap hy)),
   ("axpy, second source", t (Vector.tensorAxpy a b.toVector bmap y.toVector ymap hy) (ArrayType.tensorAxpy (Ks := Ks) a b bmap y ymap hy)),
   ("scal", t (Vector.tensorScal a y.toVector ymap hy) (ArrayType.tensorScal (Ks := Ks) a y ymap hy)),
   ("mul", t (Vector.tensorMul x.toVector xmap y.toVector ymap hy) (ArrayType.tensorMul (Ks := Ks) x xmap y ymap hy)),
   ("copySlice", t (Vector.copySlice b.toVector bmap y.toVector ymap hy) (ArrayType.copySlice (Ks := Ks) b bmap y ymap hy)),
   ("scatterAdd", t (Vector.tensorScatterAdd x.toVector xmap y.toVector ymap) (ArrayType.tensorScatterAdd (Ks := Ks) x xmap y ymap)),
   ("scatterAdd onto a broadcast axis", t (Vector.tensorScatterAdd x.toVector xmap b.toVector bmap)
      (ArrayType.tensorScatterAdd (Ks := Ks) x xmap b bmap))]

/-- The loops over lines (strides 1 to 4, offsets, lengths 0 to 33) and over grids (row-major, column-major, broadcast), and the matrix
products over the same grids. -/
def allLoops (key : K → List UInt64) (mk : (n salt : Nat) → Tensor K (Fin n)) : List (String × Outcome) := Id.run do
  let a := mk 64 99
  let mut os := []
  for len in [0, 1, 2, 3, 4, 5, 7, 8, 9, 16, 17, 33] do
    for (inc, off) in [(1, 0), (1, 3), (2, 1), (3, 0), (4, 5)] do
      let n := off + len * inc + 2
      if h : (off + len * inc ≤ n ∧ inc ≠ 0) ∧ 2 ≤ n then
        let s := a[(⟨(len * 5 + inc) % 64, Nat.mod_lt _ (by decide)⟩ : Fin 64)]
        os := os ++ (loops key (mk n 1) (line len n off inc h.1) (mk n 2) (FinHTupleMap.const h(len) h(n) h(1) (by simp; omega))
          (mk n 3) (line len n off inc h.1) (injective_line _) s).map fun (w, o) => (s!"{w}, length {len}, stride {inc}, offset {off}", o)
  for (p, q) in [(0, 3), (3, 0), (1, 1), (1, 7), (7, 1), (3, 5), (6, 4), (9, 8)] do
    let row := FinHTupleMap.rowMajorMap h(p, q)
    let col := FinHTupleMap.colMajorMap h(p, q)
    let x := mk _ 11
    let y := mk _ 12
    os := os ++ (loops key x col y row (mk _ 13) row (FinHTupleMap.Lemmas.injective_rowMajorMap _) a[(5 : Fin 64)]).map
      fun (w, o) => (s!"{w}, {p} × {q}", o)
  let cmp {n : Nat} (v : Vector K n) (w : Tensor K (Fin n)) : Outcome :=
    compareBy key (fun k => toString (key k)) v.toArray w.toVector.toArray
  let al := a[(7 : Fin 64)]
  for (p, q, k) in [(0, 3, 2), (3, 0, 2), (3, 2, 0), (1, 1, 1), (1, 7, 3), (7, 1, 5), (5, 4, 9), (6, 8, 4)] do
    let hl (n : Nat) (o : Nat) : o + n * 2 ≤ o + n * 2 + 1 ∧ 2 ≠ 0 := ⟨by omega, by decide⟩
    let xl := line q _ 1 2 (hl q 1)
    let yl := line p _ 3 2 (hl p 3)
    let Ac := FinHTupleMap.colMajorMap (h(p).prod h(q))
    let Ar := FinHTupleMap.rowMajorMap (h(p).prod h(q))
    let hAr := FinHTupleMap.Lemmas.injective_rowMajorMap (h(p).prod h(q))
    let x := mk _ 41
    let y := mk _ 42
    let M := mk _ 43
    for conj in [false, true] do
      for beta in [none, some a[(9 : Fin 64)]] do
        os := os ++ [(s!"gemv, {p} × {q}", cmp (Vector.tensorGemv conj al beta (Tensor.toVector M) Ac (Tensor.toVector x) xl (Tensor.toVector y) yl (injective_line _))
          (ArrayType.tensorGemv (Ks := Ks) conj al beta M Ac x xl y yl (injective_line _)))]
        let A := mk _ 44
        let B := mk _ 45
        let C := mk _ 46
        let am := FinHTupleMap.colMajorMap (h().prod (h(p).prod h(k)))
        let bm := FinHTupleMap.rowMajorMap (h().prod (h(k).prod h(q)))
        let cm := FinHTupleMap.rowMajorMap (h().prod (h(p).prod h(q)))
        let hc := FinHTupleMap.Lemmas.injective_rowMajorMap (h().prod (h(p).prod h(q)))
        os := os ++ [(s!"gemm, {p} × {k} × {q}", cmp
          (Vector.tensorGemm conj false al beta (Tensor.toVector A) am (Tensor.toVector B) bm (Tensor.toVector C) cm hc)
          (ArrayType.tensorGemm (Ks := Ks) conj false al beta A am B bm C cm hc))]
    os := os ++ [(s!"ger, {p} × {q}", cmp (Vector.tensorGer al (Tensor.toVector y) yl (Tensor.toVector x) xl (Tensor.toVector M) Ar hAr)
      (ArrayType.tensorGer (Ks := Ks) al y yl x xl M Ar hAr))]
  return os

end Loops

def key64 (x : Float) : List UInt64 := [bits64 x]
def key32 (x : Float32) : List UInt64 := [(bits32 x).toUInt64]
def keyC (z : Complex64) : List UInt64 := [bits64 z.re, bits64 z.im]

def stridedLoops (_ : Unit) : IO Outcome := do
  -- ordinary numbers too: a sum of floats of every kind is mostly NaN
  let os := (allLoops (Ks := Buffer Float64) key64 fun n salt => Tuning.vecOf (fun i => Tuning.num (i + salt)) n).map
      (fun (w, o) => (s!"Float64, ordinary numbers: {w}", o)) ++
    (allLoops (Ks := Buffer Complex64) keyC fun n salt => Tuning.vecOf (fun i => Tuning.cnum64 (i + salt)) n).map
      (fun (w, o) => (s!"Complex64, ordinary numbers: {w}", o)) ++
    (allLoops (Ks := Buffer Float64) key64 floats64).map (fun (w, o) => (s!"Float64: {w}", o)) ++
    (allLoops (Ks := Buffer Float32) key32 floats32).map (fun (w, o) => (s!"Float32: {w}", o)) ++
    (allLoops (Ks := Buffer Complex64) keyC fun n salt =>
      let x := floats64 (2 * n) salt
      Tensor.ofFn fun i : Fin n => (⟨x[(⟨2 * i.val, by omega⟩ : Fin (2 * n))], x[(⟨2 * i.val + 1, by omega⟩ : Fin (2 * n))]⟩ : Complex64)).map
      (fun (w, o) => (s!"Complex64: {w}", o))
  return cases os

/-! ### Blocks and views -/

/-- `View.extract` against the entries that the view reads (`View.getElem_extract`). -/
def views (_ : Unit) : IO Outcome := do
  let A : Float^[7, 10] := Tensor.ofFn fun (i, j) => (arr (floats64 70 21))[i.val * 10 + j.val]!
  let B : Tensor (SmallTensor Float h(3)) (Fin 5 × Fin 4) := Tensor.ofFn fun (i, j) =>
    SmallTensor.ofFlat fun c => (arr (floats64 60 22))[(i.val * 4 + j.val) * 3 + c.val]!
  let tr := A.mkView (Layout.swap h(10) h(7)) (J := Fin 10 × Fin 7)
  let row := (A[3, :]&).toView
  let col := (A[:, 6]&).toView
  let trB := B.mkView (Layout.swap h(4) h(5)) (J := Fin 4 × Fin 5)
  return cases [
    ("the whole", compare64 ((List.finRange 7).toArray.flatMap fun i => (List.finRange 10).toArray.map fun j => A[i, j])
      ((List.finRange 7).toArray.flatMap fun i => (List.finRange 10).toArray.map fun j => A.asView.extract[i, j])),
    ("the transpose", compare64 ((List.finRange 10).toArray.flatMap fun j => (List.finRange 7).toArray.map fun i => tr.data[tr.index (j, i)])
      ((List.finRange 10).toArray.flatMap fun j => (List.finRange 7).toArray.map fun i => tr.extract[j, i])),
    ("a row", compare64 ((List.finRange 10).toArray.map fun j => A[(3 : Fin 7), j]) ((List.finRange 10).toArray.map fun j => row.extract[j])),
    ("a column", compare64 ((List.finRange 7).toArray.map fun i => A[i, (6 : Fin 10)]) ((List.finRange 7).toArray.map fun i => col.extract[i])),
    ("the transpose, vectors", compare64
      ((List.finRange 4).toArray.flatMap fun j => (List.finRange 5).toArray.flatMap fun i => Array.ofFn fun k => (B[i, j]).getFlat k)
      ((List.finRange 4).toArray.flatMap fun j => (List.finRange 5).toArray.flatMap fun i => Array.ofFn fun k => (trB.extract[j, i]).getFlat k))]

/-- `Tensor.readBlock`, `SmallTensor.readFlat`, `SmallTensor.writeFlat` at every offset of a buffer, against its elements. -/
def blocks (_ : Unit) : IO Outcome := do
  let n := 40
  let ks : Buffer Float ← hide (Buffer.ofArray (arr (floats64 n 23)))
  let a := ks.toArray
  let new : SmallTensor Float h(2, 3) := SmallTensor.ofFlat fun k => Float.ofNat (k.val + 1) / 3.0
  let odd : SmallTensor Float h(7) := SmallTensor.ofFlat fun k => Float.ofNat (k.val + 1) / 7.0
  for off in [0:n] do
    if h : off + 5 * 1 ≤ ArrayType.size ks then
      let t : Tensor Float (Fin 5) := Tensor.readBlock ks off h
      if let .refuted w := compare64 (a.extract off (off + 5)) (arr t) then return .refuted s!"readBlock at {off}: {w}"
    if h : off + (h(2, 3) : Shape _).numel ≤ ArrayType.size ks then
      let t : SmallTensor Float h(2, 3) := SmallTensor.readFlat ks off h
      if let .refuted w := compare64 (a.extract off (off + 6)) (Array.ofFn fun k => t.getFlat k) then return .refuted s!"readFlat at {off}: {w}"
      let w' := SmallTensor.writeFlat ks off new h
      let want := (Array.range n).map fun i => if off ≤ i ∧ i < off + 6 then Float.ofNat (i - off + 1) / 3.0 else a[i]!
      if let .refuted w := compare64 want w'.toArray then return .refuted s!"writeFlat at {off}: {w}"
    if h : off + (h(7) : Shape _).numel ≤ ArrayType.size ks then
      let w' := SmallTensor.writeFlat ks off odd h
      let want := (Array.range n).map fun i => if off ≤ i ∧ i < off + 7 then Float.ofNat (i - off + 1) / 7.0 else a[i]!
      if let .refuted w := compare64 want w'.toArray then return .refuted s!"writeFlat of 7 at {off}: {w}"
  if let .refuted w := compare64 (arr (floats64 n 23)) ks.toArray then return .refuted s!"the buffer that was written to changed: {w}"
  return .holds s!"every offset of {n} elements"

/-- The logical body of `Tensor.Internal.realInner`: four lanes. -/
def inner4 (a b : Array Complex64) : Float :=
  let l := Fin.foldl a.size (fun (l : Float × Float × Float × Float) k =>
    let x := a[k]; let y := b[k]!
    if k.1 % 2 = 0 then (l.1 + x.re * y.re, l.2.1 + x.im * y.im, l.2.2.1, l.2.2.2)
    else (l.1, l.2.1, l.2.2.1 + x.re * y.re, l.2.2.2 + x.im * y.im)) (0, 0, 0, 0)
  (l.1 + l.2.1) + (l.2.2.1 + l.2.2.2)

def innerK {n : Nat} (x y : Complex64^[n]) : Float := Tensor.Internal.realInner x y

def realInners (_ : Unit) : IO Outcome := do
  let mut a := #[]; let mut b := #[]
  for n in [0, 1, 2, 3, 4, 5, 8, 9, 101] do
    let x : Complex64^[n] := Tensor.ofFn fun i => ⟨Tuning.num i.val, Tuning.num (i.val + 3)⟩
    let y : Complex64^[n] := Tensor.ofFn fun i => ⟨Tuning.num (i.val + 8), if i.val % 50 == 7 then -0.0 else Tuning.num (i.val + 9)⟩
    a := a.push (inner4 (arr x) (arr y)); b := b.push (innerK x y)
  return compare64 a b s!"{a.size} lengths"

/-! ### Primitives with a precondition -/

/-- The precondition of `floorIn[lo, hi]` of one value. -/
abbrev PreIn {R : Type} [ROps R] (lo hi : Int) (x : R) : Prop := ROps.IsFinite x ∧ lo ≤ ROps.floorInt x ∧ ROps.floorInt x < hi

/-- `floorIn[lo, hi]` of a load. -/
def floorLoad (lo hi : Int) : ElemKernel .real := kernel% [xs] => return real(floorIn[↑(lo), ↑(hi)](xs[gid]))

@[kernel_extern] def truncBig : ElemKernel .real := floorLoad 0 2147483648
@[kernel_extern] def floorWide : ElemKernel .real := floorLoad (-2147483648) 2147483648

/-- The floats of `x` that satisfy the precondition, launched with its proof. -/
def floorIn64 (lo hi : Int) (c : Host.Code (floorLoad lo hi).toKernel Float)
    (hpre : ∀ (params : Env Float (floorLoad lo hi).toKernel.sig.params) (bufs : Bufs Float (floorLoad lo hi).toKernel.sig.bufs)
      (gdims : List Nat), (∀ j : Int, PreIn lo hi ((Bufs.get .here bufs).read j)) → (floorLoad lo hi).toKernel.CallsPre params bufs gdims)
    (x : Array Float) : Outcome :=
  let ys := x.filter fun v => v.isFinite && decide (lo ≤ Float64.floorInt v) && decide (Float64.floorInt v < hi)
  let n := ys.size
  let xs : Tensor Float (Fin n) := Tensor.ofFn fun i => ys[i]
  let ins : Ins Float (floorLoad lo hi).toKernel.sig.bufs := (AnyBuf.ofTensor xs, ())
  if h : PreIn lo hi (0 : Float) ∧ ∀ i : Fin n, PreIn lo hi xs[i] then
    let init : Tensor Float (Fin n) := vec n fun _ => 0
    have hp := hpre () (Ins.views _ ins) [n] (AnyBuf.Lemmas.forall_read_ofTensor xs h.1 h.2)
    let cmp (what : String) (t : Tensor Float (Fin n)) : Outcome :=
      compare64 (arr ((floorLoad lo hi).toKernel.evalTensorAt () ins [n] 0 init)) (arr t) s!"{n} values, {what}"
    let (jit, said) := jitCase (jitRun (floorLoad lo hi).toKernel () ins [n] 0 init true fun _ => hp) true cmp
    match Outcome.all ([("the compiled kernel", cmp "the compiled kernel" (c.runAtPre () ins [n] 0 init hp))] ++ jit) with
    | .holds _ => .holds s!"{n} values{said}"
    | o => o
  else .error "the precondition fails"

def floorIn32 (lo hi : Int) (c : Host.Code (floorLoad lo hi).toKernel Float32)
    (hpre : ∀ (params : Env Float32 (floorLoad lo hi).toKernel.sig.params) (bufs : Bufs Float32 (floorLoad lo hi).toKernel.sig.bufs)
      (gdims : List Nat), (∀ j : Int, PreIn lo hi ((Bufs.get .here bufs).read j)) → (floorLoad lo hi).toKernel.CallsPre params bufs gdims)
    (x : Array Float32) : Outcome :=
  let ys := x.filter fun v => v.isFinite && decide (lo ≤ Float32.floorInt v) && decide (Float32.floorInt v < hi)
  let n := ys.size
  let xs : Tensor Float32 (Fin n) := Tensor.ofFn fun i => ys[i]
  let ins : Ins Float32 (floorLoad lo hi).toKernel.sig.bufs := (AnyBuf.ofTensor xs, ())
  if h : PreIn lo hi (0 : Float32) ∧ ∀ i : Fin n, PreIn lo hi xs[i] then
    let init : Tensor Float32 (Fin n) := vec n fun _ => 0
    have hp := hpre () (Ins.views _ ins) [n] (AnyBuf.Lemmas.forall_read_ofTensor xs h.1 h.2)
    let cmp (what : String) (t : Tensor Float32 (Fin n)) : Outcome :=
      compare32 (arr ((floorLoad lo hi).toKernel.evalTensorAt () ins [n] 0 init)) (arr t) s!"{n} values, {what}"
    let (jit, said) := jitCase (jitRun (floorLoad lo hi).toKernel () ins [n] 0 init true fun _ => hp) true cmp
    match Outcome.all ([("the compiled kernel", cmp "the compiled kernel" (c.runAtPre () ins [n] 0 init hp))] ++ jit) with
    | .holds _ => .holds s!"{n} values{said}"
    | o => o
  else .error "the precondition fails"

def floorIns (_ : Unit) : IO Outcome := do
  let e := (2147483648.0 : Float)
  let e32 := (2147483648.0 : Float32)
  let x := ties64 () ++ #[Float.ofBits (e.toBits - 1), -e, Float.ofBits ((-e).toBits - 1), e - 0.5, -e + 0.5] ++ arr (floats64 4096 31)
  let y := ties32 () ++ #[Float32.ofBits (e32.toBits - 1), -e32, Float32.ofBits ((-e32).toBits - 1)] ++ arr (floats32 4096 31)
  return cases [("[0, 2^31), Float64", floorIn64 _ _ truncBig.host64 truncBig.callsPre_of_loads x),
    ("[-2^31, 2^31), Float64", floorIn64 _ _ floorWide.host64 floorWide.callsPre_of_loads x),
    ("[0, 2^31), Float32", floorIn32 _ _ truncBig.host32 truncBig.callsPre_of_loads y),
    ("[-2^31, 2^31), Float32", floorIn32 _ _ floorWide.host32 floorWide.callsPre_of_loads y)]

/-- `isinf(x[gid])`, `isnan(x[gid])` as `1`, `2`, `0`, on `x` and on `x - y`, `x / y`, which a compiler that assumes finite numbers folds. -/
@[kernel_extern] def kindK : ElemKernel .real :=
  let S : Sig := { params := [], bufs := [.real, .real] }
  let lit (m : Nat) : Expr S [] .real := .litSci m false 0
  let kind (a : Expr S [] .real) : Expr S [] .real :=
    .select (CMap.isInfPrim.call (a, ⟨⟩)) (lit 1) (.select (CMap.isNaNPrim.call (a, ⟨⟩)) (lit 2) (lit 0))
  let x : Expr S [] .real := .load .here .gid
  let y : Expr S [] .real := .load (.there .here) .gid
  { sig := S, body := .ret (.rbin .add (kind x) (.rbin .add (.rbin .mul (lit 10) (kind (.rbin .sub x y))) (.rbin .mul (lit 100) (kind (.rbin .div x y))))) }

/-! ### The stop, and the pool -/

/-- A value through `runSemantics` in this process. -/
def semantics (_ : Unit) : IO Outcome := do
  let k ← hide 41
  return .holds s!"computed {runSemantics (fun _ => "the launch of a test") (fun _ => "it has no code") fun _ => k + 1}"

def semanticsStop (_ : Unit) : IO Outcome := do
  let mut os : List (String × Outcome) := []
  for (v, runs) in [(none, false), (some "0", false), (some "", false), (some "true", false), (some " 1", false), (some "1", true)] do
    let out ← IO.Process.output { cmd := (← IO.appPath).toString, args := #["--child", "trusted/inner/semantics"],
                                  env := #[("NUMLEAN_ALLOW_SEMANTICS", v)] }
    let computed := decide ((out.stdout.splitOn "computed 42").length > 1)
    let said := decide ((out.stderr.splitOn "the launch of a test").length > 1)
    os := os ++ [(s!"NUMLEAN_ALLOW_SEMANTICS = {v}", if computed == runs && said && (out.exitCode == 0) == runs then .holds
      "as it must" else .refuted s!"computed: {computed}, the message: {said}, exit code {out.exitCode}")]
  return cases os

/-- The bits of sums, products, maps of some sizes past the thresholds of the teams, one number per operation. -/
def digest (salt : Nat) : List (String × UInt64) :=
  let n := 200000 + salt
  let m := 190
  let x : Float^[n] := Tuning.vecOf (fun i => Tuning.num (i + salt)) n
  let y : Float32^[n] := Tuning.vecOf (fun i => (Tuning.num (i + salt)).toFloat32) n
  let A : Float^[m, m] := Tensor.ofFn fun (i, j) => Tuning.num (i.val * m + j.val + salt)
  let v : Float^[m] := Tuning.vecOf (fun i => Tuning.num (i + salt)) m
  let h {k : Nat} (t : Float^[k]) : UInt64 := t.data.toArray.foldl (fun h v => mixHash h (bits64 v)) 7
  let h' {k : Nat} (t : Float32^[k]) : UInt64 := t.data.toArray.foldl (fun h v => mixHash h (bits32 v).toUInt64) 7
  let AA : Float^[m, m] := A *ᵥ A
  [("x + 0.3 x", h (x + (0.3 : Float) • x)), ("map", h (x.map fun v => v ^ 3 - ROps.exp (v / 1000.0))),
   ("map, Float32", h' (y.map fun v => v ^ 2 / 3.0 - v)), ("A x", h (A *ᵥ v)), ("A A", h (AA *ᵥ v))]

def poolInner (_ : Unit) : IO Outcome := do
  let salts ← hide [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let serial := salts.map digest
  let tasks := salts.map fun s => Task.spawn (prio := .dedicated) fun _ => digest s
  let got := tasks.map (·.get)
  for (s, a, b) in salts.zip (serial.zip got) do
    if a != b then return .refuted s!"the operands {s}: {a} alone, {b} among ten tasks"
  return .holds s!"{serial.map fun l => l.map (·.2)}"

def pool (_ : Unit) : IO Outcome := do
  let mut first : Option String := none
  for t in ["1", "2", "7", "64"] do
    match ← Tuning.inChild "trusted/inner/pool" #[("NUMLEAN_THREADS", some t)] with
    | .holds w =>
      if (first.getD w) != w then return .refuted s!"NUMLEAN_THREADS = {t} gives {w}, 1 gives {first.getD ""}"
      first := some w
    | o => return o
  return .holds "ten tasks of five operations each, in processes with 1, 2, 7 and 64 threads: the bits of the serial run"

/-! ### The tests -/

def mk (loc name : String) (layer : Layer) (gap : Gap) (target : Target) (breaks : Option Lean.Name) (doc : String)
    (run : Unit → IO Outcome) : Test := { name := "trusted/" ++ name, target, breaks, layer, gap, doc, run, loc }

def hidden : List Test := [
  mk here% "inner/semantics" .plumbing Gaps.semanticsStop (target% KernelLang.runSemantics) none "runSemantics in this process." semantics,
  mk here% "inner/pool" .exactCore Gaps.threadPool (target% KernelLang.Host.Compiled.trustedCall) none
    "Concurrent operations in this process against the same ones alone." poolInner]

def tests : List Test := [
  mk here% "rounding" .exactCore Gaps.scalarCode (target% Float64.exactFloor) none
    "exactFloor, exactCeil, exactRound (the C library's at run time) against their logical bodies, the functions of the model of floats, \
    at ties, their neighbours and 8192 floats of every kind, at both precisions." rounding,
  mk here% "fma" .exactCore Gaps.scalarCode (target% Float.fma) none
    "Float.fma and Float32.fma (the C library's at run time) against the model, on 8192 triples of every kind, and with the addend -(a b)." fmas,
  mk here% "literals" .exactCore Gaps.scalarCode (target% FastLiterals.floatOfScientificFast) none
    "NumLean's fast conversions of decimal and natural numbers against core's, on both sides of the bounds of the fast paths and with \
    exponents and mantissas that are big numbers." literals,
  mk here% "adaptive-float" .exactCore Gaps.scalarCode (target% AdaptiveFloat.grow) none
    "AdaptiveFloat.grow and foldComps against the list model, adding floats of every kind (also NaN and infinities) to expansions." grows,
  mk here% "strided-loops" .exactCore Gaps.genericLoops (target% ArrayType.tensorSum) none
    "The generic loops (sum, dot, axpy, scal, mul, copySlice, scatterAdd, gemv, ger, gemm) against their Vector definitions at Float64, Float32 and \
    Complex64: strides 1 to 4, offsets, lengths 0 to 33, row-major against column-major and broadcast grids, empty axes, on ordinary numbers and floats of every kind." stridedLoops,
  mk here% "view-extract" .plumbing Gaps.genericLoops (target% Tensor.View.extract) (some (theorem% Tensor.Lemmas.View.getElem_extract))
    "The entries that View.extract copies (the whole, a transpose, a row, a column, a transpose of vectors) against the ones the view reads." views,
  mk here% "blocks" .plumbing Gaps.genericLoops (target% Tensor.readBlock) none
    "Tensor.readBlock, SmallTensor.readFlat and writeFlat at every offset of a buffer against its elements, and that a write leaves the \
    other holder of the buffer alone." blocks,
  mk here% "real-inner" .exactCore Gaps.genericLoops (target% Tensor.Internal.realInner) none
    "The real inner product of complex tensors against its four lanes, at lengths 0 to 101." realInners,
  mk here% "floor-in" .exactCore Gaps.libOpText (target% KernelLang.Host.Compiled.trustedCall) (some ``Host.Compiled.Lemmas.runAt_eq)
    "floorIn in a compiled kernel (a conversion to int, with a correction for a negative lower bound) launched with the proof of its \
    precondition, and the same by the JIT, against the floor, up to the two ends of the range." floorIns,
  mk here% "is-inf" .exactCore Gaps.libOpText (target% KernelLang.Host.Compiled.trustedCall) (some ``Host.Compiled.Lemmas.runAt_eq)
    "isinf and isnan of x, x - y and x / y in a compiled kernel against the semantics, on floats of every kind." fun _ => return cases [
      ("Float32", binary p32 kindK kindK.host32 rfl rfl (floats32 4096 1) (floats32 4096 2)),
      ("Float64", binary p64 kindK kindK.host64 rfl rfl (floats64 4096 1) (floats64 4096 2))],
  mk here% "semantics-stop" .plumbing Gaps.semanticsStop (target% KernelLang.runSemantics) none
    "A launch without compiled code in processes with NUMLEAN_ALLOW_SEMANTICS unset, 0, empty, true, \" 1\" (each must stop with a message \
    and no value) and 1 (it computes the value)." semanticsStop,
  mk here% "pool" .exactCore Gaps.threadPool (target% KernelLang.Host.Compiled.trustedCall) (some ``Host.Compiled.Lemmas.runAt_eq)
    "Ten tasks at once compute sums, maps and matrix products large enough for a team of threads, in processes with 1, 2, 7 and 64 \
    threads: the bits of the operations alone, and the same bits for every number of threads." pool]

end NumLeanNativeFalse.Trusted
