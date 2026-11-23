import NumLeanNativeFalse.Host.Printed
import NumLeanNativeFalse.Host.Tuning
import NumLeanNativeFalse.Host.Fuzz
import NumLeanNativeFalse.Storage

/-!
# Element-wise maps compiled at the call site, the compiled folds of the maximum, fresh outputs

NumLean `914bfce7` compiles the tree of the lambda of `Tensor.map`, `zipWith`, `cmap`, `czipWith` at its call site
(`map_code`: `@[kernel_extern]` on the family `d.map_<i>`, found through the registry `Host.HasFamilyCode`), and folds
`maxEntry`, `minEntry` at `Float32`, `Float64` with kernels of the library (`Host/MapMax.lean`). The dispatch is the
tuning table of the process (`map`, `zip`, `mapMax`): from its floor on the compiled code, NumLean's loop below.
Every one is proved to be exactly the Lean function (`Host.Lemmas.toVector_mapRunFn₁`, the left fold of
`ROps.max`), so the bits must not move with the table:

* `maps/*`: maps and zips of every constructor of the tree at `Float64`, `Float32`, `Complex64`, `Complex32`, on
  floats of every kind (random bit patterns, NaNs, infinities, subnormals, signed zeros), against `Tensor.ofFn` of
  the same lambda, under the default table, one that sends every call to the compiled code and one that sends every
  call to NumLean's loops (`Tuning.under`);
* `maps/max-entry`: `maxEntry` and `minEntry` against the left fold of `ROps.max` (`Fin.foldl`).

**Fresh outputs** (`uninit/*`): a launch into a fresh output runs on memory that is not initialised
(`Buffer.withUninit`, trusted: the function must not depend on the contents, `Kernel.Covers`). The tests dirty the
memory the allocator hands out next, launch every compiled kernel of the fuzzer and of `Host/Printed.lean` with
`ElemKernel.runFlatHost`, and compare with the semantics from zeros.
-/

namespace NumLeanNativeFalse.Maps

open NumLean NumLean.Tensor NumLean.KernelLang NumLeanNativeFalse.Printed NumLeanNativeFalse.Storage

/-- Equal bits (`toBits`: one NaN for every NaN). -/
def same64 {n : Nat} (a b : Float^[n]) : List Nat :=
  (List.range n).filter fun i => (a.data.getD i 0).toBits != (b.data.getD i 0).toBits

def same32 {n : Nat} (a b : Float32^[n]) : List Nat :=
  (List.range n).filter fun i => (a.data.getD i 0).toBits != (b.data.getD i 0).toBits

def sameC64 {n : Nat} (a b : Complex64^[n]) : List Nat :=
  (List.range n).filter fun i =>
    let x := a.data.getD i ⟨0, 0⟩
    let y := b.data.getD i ⟨0, 0⟩
    x.re.toBits != y.re.toBits || x.im.toBits != y.im.toBits

def sameC32 {n : Nat} (a b : Complex32^[n]) : List Nat :=
  (List.range n).filter fun i =>
    let x := a.data.getD i ⟨0, 0⟩
    let y := b.data.getD i ⟨0, 0⟩
    x.re.toBits != y.re.toBits || x.im.toBits != y.im.toBits

/-! ### The functions, as a user writes them (`map_code` compiles each at its call site) -/

def ops64 {n : Nat} (a : Float) (x : Float^[n]) : Float^[n] :=
  x.map fun v => ROps.max (ROps.min (a * v + 0.1) (ROps.sin v - ROps.cos v / 3.0))
    (-(ROps.abs v) + ROps.sqrt (ROps.abs v) * ROps.exp (v / 4.0) - ROps.log (ROps.abs v + 1.0))
def ops64Ref {n : Nat} (a : Float) (x : Float^[n]) : Float^[n] :=
  Tensor.ofFn fun i => let v := x[i]
    ROps.max (ROps.min (a * v + 0.1) (ROps.sin v - ROps.cos v / 3.0))
      (-(ROps.abs v) + ROps.sqrt (ROps.abs v) * ROps.exp (v / 4.0) - ROps.log (ROps.abs v + 1.0))

/-- Products, quotients and sums where a fused or reassociated evaluation gives other bits. -/
def arith64 {n : Nat} (x : Float^[n]) : Float^[n] := x.map fun v => v * 0.1 + v - (v + 1e16) + 1e16 / (v * v + 0.3)
def arith64Ref {n : Nat} (x : Float^[n]) : Float^[n] :=
  Tensor.ofFn fun i => let v := x[i]; v * 0.1 + v - (v + 1e16) + 1e16 / (v * v + 0.3)

/-- Elementary functions of literals in the tree (the host prints them as calls of the C library). -/
def lits64 {n : Nat} (x : Float^[n]) : Float^[n] :=
  x.map fun v => v + ROps.exp 0.7 + ROps.sin 1e22 + ROps.log 3.3 + ROps.cos 33.3 + ROps.exp (-745.1)
def lits64Ref {n : Nat} (x : Float^[n]) : Float^[n] :=
  Tensor.ofFn fun i => x[i] + ROps.exp 0.7 + ROps.sin 1e22 + ROps.log 3.3 + ROps.cos 33.3 + ROps.exp (-745.1)

def zip64 {n : Nat} (c : Float) (x y : Float^[n]) : Float^[n] :=
  x.zipWith (fun u v => u * v + c * (u - v) / (v * v + 1.0) + ROps.max u v - ROps.min v u) y
def zip64Ref {n : Nat} (c : Float) (x y : Float^[n]) : Float^[n] :=
  Tensor.ofFn fun i => let u := x[i]; let v := y[i]
    u * v + c * (u - v) / (v * v + 1.0) + ROps.max u v - ROps.min v u

def ops32 {n : Nat} (a : Float32) (x : Float32^[n]) : Float32^[n] :=
  x.map fun v => ROps.max (ROps.min (a * v + 1.5) (ROps.sin v - ROps.cos v / 3.0))
    (-(ROps.abs v) + ROps.sqrt (ROps.abs v) * ROps.exp (v / 4.0) - ROps.log (ROps.abs v + 1.0))
def ops32Ref {n : Nat} (a : Float32) (x : Float32^[n]) : Float32^[n] :=
  Tensor.ofFn fun i => let v := x[i]
    ROps.max (ROps.min (a * v + 1.5) (ROps.sin v - ROps.cos v / 3.0))
      (-(ROps.abs v) + ROps.sqrt (ROps.abs v) * ROps.exp (v / 4.0) - ROps.log (ROps.abs v + 1.0))

def arith32 {n : Nat} (x : Float32^[n]) : Float32^[n] := x.map fun v => v * 0.1 + v - (v + 1e7) + 1e7 / (v * v + 0.3)
def arith32Ref {n : Nat} (x : Float32^[n]) : Float32^[n] :=
  Tensor.ofFn fun i => let v := x[i]; v * 0.1 + v - (v + 1e7) + 1e7 / (v * v + 0.3)

def lits32 {n : Nat} (x : Float32^[n]) : Float32^[n] :=
  x.map fun v => v + ROps.exp 0.7 + ROps.sin 100000.0 + ROps.log 3.3 + ROps.cos 33.3 + ROps.exp (-87.3)
def lits32Ref {n : Nat} (x : Float32^[n]) : Float32^[n] :=
  Tensor.ofFn fun i => x[i] + ROps.exp 0.7 + ROps.sin 100000.0 + ROps.log 3.3 + ROps.cos 33.3 + ROps.exp (-87.3)

def zip32 {n : Nat} (x y : Float32^[n]) : Float32^[n] :=
  x.zipWith (fun u v => u * v + 0.3 * (u - v) / (v * v + 1.0) + ROps.max u v) y
def zip32Ref {n : Nat} (x y : Float32^[n]) : Float32^[n] :=
  Tensor.ofFn fun i => let u := x[i]; let v := y[i]; u * v + 0.3 * (u - v) / (v * v + 1.0) + ROps.max u v

def cops64 {n : Nat} (c : Complex64) (s : Float) (x : Complex64^[n]) : Complex64^[n] :=
  x.cmap fun z => (c * z - star z) / (z + (1.5 : Complex64)) + RCOps.make (RCOps.cabs z * s) (RCOps.re z)
def cops64Ref {n : Nat} (c : Complex64) (s : Float) (x : Complex64^[n]) : Complex64^[n] :=
  Tensor.ofFn fun i => let z := x[i]
    (c * z - star z) / (z + (1.5 : Complex64)) + RCOps.make (RCOps.cabs z * s) (RCOps.re z)

def czip64 {n : Nat} (c : Complex64) (x y : Complex64^[n]) : Complex64^[n] :=
  x.czipWith (fun u v => u * star v + c * (u - v) / v) y
def czip64Ref {n : Nat} (c : Complex64) (x y : Complex64^[n]) : Complex64^[n] :=
  Tensor.ofFn fun i => x[i] * star y[i] + c * (x[i] - y[i]) / y[i]

def cops32 {n : Nat} (c : Complex32) (x : Complex32^[n]) : Complex32^[n] :=
  x.cmap fun z => RCOps.make (RCOps.cabs z) (RCOps.im z) / (c * z + 1)
def cops32Ref {n : Nat} (c : Complex32) (x : Complex32^[n]) : Complex32^[n] :=
  Tensor.ofFn fun i => RCOps.make (RCOps.cabs x[i]) (RCOps.im x[i]) / (c * x[i] + 1)

/-! ### Data -/

/-- Complex data from the floats of every kind. -/
def cdata64 (n salt : Nat) : Complex64^[n] :=
  let a := floats64 n salt
  let b := floats64 n (salt + 17)
  Tensor.ofFn fun i => ⟨a[i], b[i]⟩

def cdata32 (n salt : Nat) : Complex32^[n] :=
  let a := floats32 n salt
  let b := floats32 n (salt + 17)
  Tensor.ofFn fun i => ⟨a[i], b[i]⟩

/-- The left fold of the maximum (`Tensor.maxEntry` is `mapMax id`, the left fold of `ROps.max`). -/
def foldMax64 {n : Nat} (x : Float^[n + 1]) : Float := Fin.foldl n (fun a i => ROps.max a x[i.succ]) x[0]
def foldMin64 {n : Nat} (x : Float^[n + 1]) : Float := -(Fin.foldl n (fun a i => ROps.max a (-x[i.succ])) (-x[0]))
def foldMax32 {n : Nat} (x : Float32^[n + 1]) : Float32 := Fin.foldl n (fun a i => ROps.max a x[i.succ]) x[0]
def foldMin32 {n : Nat} (x : Float32^[n + 1]) : Float32 :=
  -(Fin.foldl n (fun a i => ROps.max a (-x[i.succ])) (-x[0]))

/-- Data for the maximum: signed zeros only, NaNs among zeros, and the floats of every kind. -/
def maxData64 (kind n : Nat) : Float^[n + 1] :=
  let r := floats64 (n + 1) 5
  Tensor.ofFn fun i =>
  match kind with
  | 0 => if (i.val * 7 + 3) % 5 < 2 then -0.0 else 0.0
  | 1 => if i.val % 211 == 17 then Float.ofBits (0x7ff8000000000000 + i.val.toUInt64)
         else if i.val % 2 == 0 then -0.0 else 0.0
  | 2 => r[i]
  | _ => -(1.0 / 0.0)

def maxData32 (kind n : Nat) : Float32^[n + 1] :=
  let r := floats32 (n + 1) 5
  Tensor.ofFn fun i =>
  match kind with
  | 0 => if (i.val * 7 + 3) % 5 < 2 then -0.0 else 0.0
  | 1 => if i.val % 211 == 17 then Float32.ofBits (0x7fc00000 + i.val.toUInt32)
         else if i.val % 2 == 0 then -0.0 else 0.0
  | 2 => r[i]
  | _ => -(1.0 / 0.0)

/-! ### The inner tests (in a process with a tuning table) -/

def bad (what : String) (l : List Nat) : List String := if l.isEmpty then [] else [s!"{what} at {l.take 4} ({l.length})"]

def realInner (_ : Unit) : IO Outcome := do
  let mut out : List String := []
  let mut count := 0
  for n in [300, 5000] do
    let x := floats64 n 1
    let y := floats64 n 2
    let x32 := floats32 n 1
    let y32 := floats32 n 2
    out := out ++ bad s!"ops64 n={n}" (same64 (ops64 0.7 x) (ops64Ref 0.7 x)) ++
      bad s!"arith64 n={n}" (same64 (arith64 x) (arith64Ref x)) ++
      bad s!"lits64 n={n}" (same64 (lits64 x) (lits64Ref x)) ++
      bad s!"zip64 n={n}" (same64 (zip64 1.3 x y) (zip64Ref 1.3 x y)) ++
      bad s!"ops32 n={n}" (same32 (ops32 0.7 x32) (ops32Ref 0.7 x32)) ++
      bad s!"arith32 n={n}" (same32 (arith32 x32) (arith32Ref x32)) ++
      bad s!"lits32 n={n}" (same32 (lits32 x32) (lits32Ref x32)) ++
      bad s!"zip32 n={n}" (same32 (zip32 x32 y32) (zip32Ref x32 y32))
    count := count + 8
  return if out.isEmpty then .holds s!"{count} maps and zips at Float64 and Float32, bit for bit"
    else .refuted s!"other bits than the Lean function: {out}"

def complexInner (_ : Unit) : IO Outcome := do
  let mut out : List String := []
  let c64 : Complex64 := ⟨0.3, -1.7⟩
  let c32 : Complex32 := ⟨0.3, -1.7⟩
  for n in [300, 5000] do
    let x := cdata64 n 1
    let y := cdata64 n 2
    let x32 := cdata32 n 1
    out := out ++ bad s!"cops64 n={n}" (sameC64 (cops64 c64 2.5 x) (cops64Ref c64 2.5 x)) ++
      bad s!"czip64 n={n}" (sameC64 (czip64 c64 x y) (czip64Ref c64 x y)) ++
      bad s!"cops32 n={n}" (sameC32 (cops32 c32 x32) (cops32Ref c32 x32))
  return if out.isEmpty then .holds "6 complex maps and zips at Complex64 and Complex32, bit for bit"
    else .refuted s!"other bits than the Lean function: {out}"

def maxInner (_ : Unit) : IO Outcome := do
  let mut out : List String := []
  for kind in [0, 1, 2, 3] do
    for n in [0, 1, 511, 512, 513, 4999] do
      let x := maxData64 kind n
      let x32 := maxData32 kind n
      if x.maxEntry.toBits != (foldMax64 x).toBits then
        out := out ++ [s!"maxEntry Float64 kind {kind} n={n + 1}: {x.maxEntry} against {foldMax64 x}"]
      if x.minEntry.toBits != (foldMin64 x).toBits then
        out := out ++ [s!"minEntry Float64 kind {kind} n={n + 1}: {x.minEntry} against {foldMin64 x}"]
      if x32.maxEntry.toBits != (foldMax32 x32).toBits then
        out := out ++ [s!"maxEntry Float32 kind {kind} n={n + 1}: {x32.maxEntry} against {foldMax32 x32}"]
      if x32.minEntry.toBits != (foldMin32 x32).toBits then
        out := out ++ [s!"minEntry Float32 kind {kind} n={n + 1}: {x32.minEntry} against {foldMin32 x32}"]
  return if out.isEmpty then .holds "maxEntry, minEntry at Float64 and Float32: 4 kinds of data, 6 sizes, bit for bit"
    else .refuted s!"not the left fold of ROps.max: {out.take 4}"

/-! ### Fresh outputs -/

/-- Leaves `n` floats of `v` in memory that the allocator hands out next. -/
@[noinline] def dirty32 (n : Nat) (v : Float32) : IO Unit := do
  let t : Float32^[n] := Tensor.ofFn fun _ => v
  if t.data.size == 1234567 then IO.println "?"

/-- One kernel of the fuzzer into a fresh output, after dirtying the memory. -/
def freshFuzz (s : Nat) (c : Host.Code (Gen.gKernel (UInt64.ofNat s)).toKernel Float32) : IO (Option String) := do
  let n := 41
  let x : Tensor Float32 (Fin 29) := marks p32 29 1
  let y : Tensor Float32 (Fin 53) := marks p32 53 1000
  let t := Gen.tbuf 37 s
  for (p, q) in Gen.paramSets, flag in [true, false, true, false, false, true, true, false, true, false, true, false] do
    let params : Env Float32 (Gen.gKernel (UInt64.ofNat s)).toKernel.sig.params := (p, (q, (flag, ())))
    let ins : Ins Float32 (Gen.gKernel (UInt64.ofNat s)).toKernel.sig.bufs :=
      (AnyBuf.ofTensor x, (AnyBuf.ofInt32 t, (AnyBuf.ofTensor y, ())))
    let spec := arr ((Gen.gKernel (UInt64.ofNat s)).toKernel.evalTensor params ins [n] (vec n fun _ => 0))
    dirty32 n 1234567.0
    let got := arr ((Gen.gKernel (UInt64.ofNat s)).runFlatHost c params ins [n])
    if let .refuted w := compare32 spec got then
      return some s!"random kernel {s}, p = {p}, q = {q}, flag = {flag}: {w}"
  return none

def freshAll (_ : Unit) : IO Outcome := do
  let mut k := 0
  for ⟨s, c⟩ in Fuzz.tableA ++ Fuzz.tableB ++ Fuzz.tableC do
    k := k + 1
    if let some w ← freshFuzz s c then return .refuted w
  -- a kernel with loops, branches and a loaded index, over three axes
  return .holds s!"{k} kernels of the fuzzer, 12 parameter sets each, into memory left with 1234567.0: every entry stored"

/-- `withUninit` of `m` elements gives a buffer of `m` elements. -/
def uninitSize (_ : Unit) : IO Outcome := do
  let mut out : List String := []
  for m in [0, 1, 7, 1000, 100000] do
    dirty32 m 3.0
    let s := Buffer.withUninit (K := Float32) m (fun xs _ => xs.size) (fun _ _ hx hy => by rw [hx, hy])
    if s != m then out := out ++ [s!"{m}: {s}"]
  return if out.isEmpty then .holds "sizes 0, 1, 7, 1000, 100000" else .refuted s!"other sizes: {out}"

/-- **A function of the contents that is constant for the logic**: through `fitsWord` (the constant `true` at run
time, `false` for a storage of `2 ^ 64` units), the middle entry of the buffer, else `0`. Its result does not depend
on the contents for the logic (`hf`), so `withUninit` may run it on memory that is not initialised. -/
def peek (m : Nat) (xs : Buffer Float32) (_ : xs.size = m) : UInt32 :=
  if fitsWord (K := Unit) (2 ^ 64 : Nat) then (xs.getD (m / 2) 0).toBits else 0

theorem peek_const (m : Nat) (xs ys : Buffer Float32) (hx : xs.size = m) (hy : ys.size = m) :
    peek m xs hx = peek m ys hy := by
  have h : fitsWord (K := Unit) (2 ^ 64 : Nat) = false := by
    cases e : fitsWord (K := Unit) (2 ^ 64 : Nat)
    · rfl
    · have h := lt_usize_size_half_of_fitsWord e
      have hs : ArrayType.size (K := Unit) (2 ^ 64 : Nat) = 2 ^ 64 := rfl
      rw [hs] at h
      rcases USize.size_eq with e | e <;> rw [e] at h <;> omega
  unfold peek
  rw [h]
  rfl

/-- `withUninit 4 peek`, with memory of the same size left with `v` just before. -/
@[noinline] def peekAfter (m : Nat) (v : Float32) : IO UInt32 := do
  dirty32 m v
  return Buffer.withUninit (K := Float32) m (peek m) (peek_const m)

def uninitPeek (_ : Unit) : IO Outcome := do
  let mut seen : List UInt32 := []
  for m in [4, 64, 1000, 2000, 30000] do
    for v in [7.0, 1234567.0, -3.5] do
      seen := seen ++ [← peekAfter m v]
  return if seen.all (· == 0) then .holds s!"{seen}" else
    .refuted s!"withUninit m (peek m) is 0 for the logic (peek is constant: fitsWord of 2^64 units is false), and at \
      run time, for m = 4, 64, 1000, 2000, 30000 after memory was left with 7.0, 1234567.0, -3.5: \
      {seen.map (hex ·.toNat)}: the bits of memory that was not initialised (0x40e00000, 0x4996b438, 0xc0600000)"

def mk (loc name : String) (layer : Layer) (gap : Gap) (target : Target) (breaks : Option Lean.Name) (doc : String)
    (run : Unit → IO Outcome) (assumes : Option String := none) : Test :=
  { name, target, breaks, layer, gap, doc, run, loc, assumes }

def hidden : List Test := [
  mk here% "maps/inner/real" .plumbing Gaps.mapCode (trusted% KernelLang.Host.MapCode.compileAt "compiles the tree at the call site") none
    "Maps and zips at Float64 and Float32 in this process's tables." realInner,
  mk here% "maps/inner/complex" .plumbing Gaps.mapCode (trusted% KernelLang.Host.MapCode.compileAt "compiles the tree at the call site") none
    "Complex maps and zips in this process's tables." complexInner,
  mk here% "maps/inner/max" .plumbing Gaps.mapCode (trusted% KernelLang.Host.maxVar64 "the compiled fold of the library") none
    "maxEntry, minEntry in this process's tables." maxInner]

def under3 (inner : String) : IO Outcome := do
  let d ← Tuning.under inner "default"
  let k ← Tuning.under inner "kernel"
  let g ← Tuning.under inner "generic"
  return cases [("default table", d), ("every call compiled", k), ("every call to NumLean's loops", g)]

def tests : List Test := [
  mk here% "maps/real" .exactCore Gaps.mapCode (trusted% KernelLang.Host.MapCode.compileAt "compiles the tree at the call site")
    (some ``Host.Lemmas.toVector_mapRunFn₁)
    "x.map f and x.zipWith f y at Float64 and Float32 for f of every constructor of the tree (+ - * /, abs, sqrt, exp, \
    log, sin, cos, min, max, literals, captured scalars; elementary functions of literals; sums where a fused or \
    reassociated evaluation gives other bits), on 300 and 5000 floats of every kind, against Tensor.ofFn of the same \
    lambda, under the default table, a table that sends every call to the compiled code and one that sends none."
    fun _ => under3 "maps/inner/real",
  mk here% "maps/complex" .exactCore Gaps.mapCode (trusted% KernelLang.Host.MapCode.compileAt "compiles the tree at the call site")
    (some ``Host.Lemmas.toVector_cmapRunFn₁)
    "x.cmap f and x.czipWith f y at Complex64 and Complex32 (complex + - * /, star, make, cabs, re) on parts of every \
    kind, against Tensor.ofFn of the same lambda, under the three tables." fun _ => under3 "maps/inner/complex",
  mk here% "maps/max-entry" .exactCore Gaps.mapCode (trusted% KernelLang.Host.maxVar64 "the compiled fold of the library")
    (some ``Ops.Lemmas.mapMaxR_eq_foldl)
    "maxEntry and minEntry at Float64 and Float32 of 1 to 5000 entries (signed zeros only, NaNs among signed zeros, \
    floats of every kind, -inf only) against the left fold of ROps.max (Fin.foldl), under the three tables." fun _ =>
    under3 "maps/inner/max",
  mk here% "uninit/fresh-outputs" .plumbing Gaps.uninitStorage (target% Buffer.withUninit)
    (some ``Host.Code.Lemmas.runNew_eq)
    "Every compiled kernel of the fuzzer, 12 parameter sets each, launched into a fresh output (ElemKernel.runFlatHost: \
    Buffer.withUninit, memory that is not initialised) right after memory of the same size was left with 1234567.0, \
    against the semantics from zeros: every entry must be stored." freshAll,
  mk here% "uninit/size" .plumbing Gaps.uninitStorage (target% Buffer.withUninit) (some ``UninitStorage.withUninit_eq)
    "withUninit m (fun xs _ => xs.size) for m from 0 to 100000 after dirtying memory: m." uninitSize,
  mk here% "uninit/through-fits-word" .plumbing Gaps.uninitStorage (target% Buffer.withUninit)
    (some ``UninitStorage.withUninit_eq)
    "withUninit m (peek m), where peek reads an entry only when fitsWord of a storage of 2^64 units holds: constant 0 \
    for the logic (proved, so withUninit accepts it), an entry of memory that was not initialised at run time (left \
    with a value by an allocation of the same size just before). The documented belief fitsWord, carried into \
    uninitialised memory: the value of a term then depends on what the allocator hands out." uninitPeek]

end NumLeanNativeFalse.Maps
