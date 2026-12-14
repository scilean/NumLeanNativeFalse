import NumLeanNativeFalse.Device.LibOps
import NumLeanNativeFalse.Host.Maps

/-!
# The kernels of the port (NumLean `914bfce7`, NumLeanOpenCL `5bcacd4`) on the device

Every method of the device algebra is a function of NumLean's kernel language that is generic in the scalar: the
real algebra `tensorRingOpsByLanes` (sums and dots by lanes, the matrix-vector product with the lanes chosen by
the shape `Ops.gemvLanesD`, the register-blocked product and **the pipelined product `gemmPipe`** with the exact
loads `Gemm.ExactOK` for blocks of 128 and 64), the complex algebra `Cx.tensorRingOpsLanes … (fused := true)` (the
register-blocked complex product with **fused sums**, `cgemmRegBF`, `Cx.fusedDot`), the sum of a map by lanes with
the tree at the loads (`Ops.mapSumByLanes`) and the fold of the maximum by segments (`Ops.mapMaxSeg2`). Its value is
fixed by the semantics in the model of the device scalars, which is the host's for `+ - *`, `fma` and comparisons.
So the same function at `Float32` on the host must give the same bits as the launch on the device, whatever the order of its sums
(gap `device-text`). On the host NumLean runs it by the JIT, whose C comes from the same printer as the OpenCL of the device: an error of
both would not show. **So these tests run with `NUMLEAN_JIT=off`**, in processes of their own, where the host evaluates the semantics by
the interpreter of the kernel language (`interpreted`):

* `device/port/ring32`, `ring64`: every method of the real algebra on sizes that pick each kernel (sums of 1 to
  100003 entries, `gemmNew` of `128³` and `64³` (pipelined), `256 x 128 x 64`, `130 x 66 x 33`, matrix-vector
  products of 3 to 1000 rows and 33 to 4097 columns) against the host;
* `device/port/complex32`, `complex64`: the same for the complex algebra with fused sums;
* `device/port/map-sum`: `x.mapSum f` (the instance: `Ops.mapSumByLanes (reduceGroups n)`) against the same on the
  host;
* `device/port/map-max`: `maxEntry`, `minEntry` (`Ops.mapMaxSeg2`, exactly the left fold because `ROps.max` is
  associative on the device scalars: `CLFloat32.rmax_assoc`) on signed zeros, NaNs among zeros, subnormals and floats
  of every kind, from 1 to 10^6 + 3 entries, against the left fold on the host;
* `device/port/cgemm-bound`: the fused complex product is promised only the rounding law of
  `LawfulRoundingComplexTensorRingOps` (`Ops.Lemmas.cgemmNewFused_error_le`); its error at products whose terms cancel,
  computed exactly in integers, against that bound;
* `device/port/copies`: the device `TensorType` (copies by NumLean's kernels since NumLeanOpenCL `df81886`, global
  sizes rounded up to multiples of 64 behind a guard) at sizes around the multiples of 64, strided, with NaN payloads,
  against the host, bit for bit and byte for byte.
-/

namespace NumLeanNativeFalse.DevicePort

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse.Tuning NumLeanNativeFalse.Maps

/-! ### The real and complex algebras, against the same functions on the host -/

section
variable {K Ks : Type} [RingOps K] [Star K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]

/-- Every method of an algebra on operands that pick each kernel, as hashes of the bits of the results. -/
def probeBig (A : TensorRingOps Ks K) (f : Nat → K) (bits : K → UInt64) (big : Bool) : List (String × UInt64) :=
  let hashT {m : Nat} (t : K^[m]) : UInt64 := (List.finRange m).foldl (fun h i => mixHash h (bits t[i])) 0
  let sums := ([1, 1000, 32769] ++ (if big then [100003] else [])).map fun n =>
    let row : Layout h(n) h(n) := Layout.id h(n)
    let x := vecOf f n
    let y := vecOf (fun i => f (i + 7)) n
    [(s!"sum {n}", bits (A.tensorSum x row)), (s!"dot {n}", bits (A.tensorDot x row y row))]
  let gemm (I J Kd : Nat) : String × UInt64 :=
    let a := vecOf (fun i => f (3 * i + 1)) (h(I).prod h(Kd)).numel
    let b := vecOf (fun i => f (5 * i + 2)) (h(Kd).prod h(J)).numel
    (s!"gemmNew {I}x{J}x{Kd}", hashT (A.tensorGemmNew false false (f 1) a (Layout.rowMajor (h(I).prod h(Kd))).unitBatch
      b (Layout.rowMajor (h(Kd).prod h(J))).unitBatch))
  let gemv (I J : Nat) : String × UInt64 :=
    let a := vecOf (fun i => f (3 * i + 1)) (h(I).prod h(J)).numel
    let x := vecOf (fun i => f (i + 11)) J
    (s!"gemvNew {I}x{J}", hashT (A.tensorGemvNew false (f 2) a (Layout.rowMajor (h(I).prod h(J))) x (Layout.id h(J))))
  sums.flatten ++
    [gemm 1 1 1, gemm 24 24 24, gemm 64 64 64, gemm 130 66 33] ++
    (if big then [gemm 128 128 128, gemm 256 128 64] else []) ++
    [gemv 7 33, gemv 3 4097, gemv 600 100] ++ (if big then [gemv 1000 64] else [])

end

/-- The two lists of hashes: `holds`, or the methods that differ. -/
def against (host dev : List (String × UInt64)) (what : String) : Outcome :=
  let bad := ((host.zip dev).filter fun (a, b) => a.2 != b.2).map (·.1.1)
  if bad.isEmpty && host.length == dev.length then .holds s!"{host.length} calls, bit for bit ({what})"
  else .refuted s!"other bits than the same function on the host ({what}): {bad}"

def num32 (i : Nat) : Float32 := (num i).toFloat32

def ring32 (_ : Unit) : Outcome :=
  let host := probeBig (tensorRingOpsByLanes (R := Float32) (Rs := Buffer Float32) OpenCL.Tuning.current.f32) num32 (·.toBits.toUInt64) true
  let dev := probeBig deviceRingOps32 (fun i => (OpenCLType.toDevice (num32 i) : CLFloat32))
    (fun x => (OpenCLType.toHost x : Float32).toBits.toUInt64) true
  against host dev "tensorRingOpsByLanes at Float32"

def ring64 (_ : Unit) : Outcome :=
  let host := probeBig (tensorRingOpsByLanes (R := Float64) (Rs := Buffer Float64) OpenCL.Tuning.current.f64) num Float.toBits false
  let dev := probeBig deviceRingOps64 (fun i => (OpenCLType.toDevice (num i) : CLFloat64))
    (fun x => (OpenCLType.toHost x : Float).toBits) false
  against host dev "tensorRingOpsByLanes at Float64"

def cx32 (_ : Unit) : Outcome :=
  let host := probeBig (Cx.tensorRingOpsLanes (R := Float32) (K := Complex32) (Ks := Buffer Complex32) OpenCL.Tuning.current.c32 true) cnum32 bits32c false
  let dev := probeBig deviceCxLanes32 (fun i => (OpenCLType.toDevice (cnum32 i) : CLComplex32))
    (fun z => bits32c (OpenCLType.toHost z)) false
  against host dev "Cx.tensorRingOpsLanes (fused) at Complex32"

def cx64 (_ : Unit) : Outcome :=
  let host := probeBig (Cx.tensorRingOpsLanes (R := Float64) (K := Complex64) (Ks := Buffer Complex64) OpenCL.Tuning.current.c64 true) cnum64 bits64c false
  let dev := probeBig deviceCxLanes64 (fun i => (OpenCLType.toDevice (cnum64 i) : CLComplex64))
    (fun z => bits64c (OpenCLType.toHost z)) false
  against host dev "Cx.tensorRingOpsLanes (fused) at Complex64"

/-! ### The sum of a map -/

/-- `x.mapSum (fun v => v * v + 0.5)` on the device, and its value by the same function on the host. -/
def mapSum32 (n : Nat) : Outcome :=
  let x : Float32^[n] := vecOf num32 n
  let xD : CLFloat32^[n] := Tensor.ofHost x
  let dev : Float32 := OpenCLType.toHost (xD.mapSum fun v => v * v + 0.5)
  let k : MapExpr Float32 1 0 := .add (.mul (.var 0) (.var 0)) (.lit 0.5)
  let host := (Ops.mapSumByLanes (reduceGroups OpenCL.Tuning.current.f32 n) k ![] x (Layout.id h(n)))[(0 : Fin 1)]
  if dev.toBits == host.toBits then .holds s!"{n}: {host}"
  else .refuted s!"x.mapSum (v * v + 0.5) of {n} entries: device {show32 dev}, Ops.mapSumByLanes on the host {show32 host}"

def mapSum64 (n : Nat) : Outcome :=
  let x : Float^[n] := vecOf num n
  let xD : CLFloat64^[n] := Tensor.ofHost x
  let dev : Float := OpenCLType.toHost (xD.mapSum fun v => v * v + 0.5)
  let k : MapExpr Float 1 0 := .add (.mul (.var 0) (.var 0)) (.lit 0.5)
  let host := (Ops.mapSumByLanes (reduceGroups OpenCL.Tuning.current.f64 n) k ![] x (Layout.id h(n)))[(0 : Fin 1)]
  if dev.toBits == host.toBits then .holds s!"{n}: {host}"
  else .refuted s!"x.mapSum (v * v + 0.5) of {n} entries: device {show64 dev}, Ops.mapSumByLanes on the host {show64 host}"

def mapSums (_ : Unit) : IO Outcome := do
    let r := [1, 1000, 32767, 32768, 32769, 200003].map fun n => (s!"Float32 {n}", mapSum32 n)
    if ← hasFp64 then return cases (r ++ [1000, 32769, 200003].map fun n => (s!"Float64 {n}", mapSum64 n))
    else return noteFp64 (cases r)

/-! ### The maximum -/

/-- Subnormals of both signs, among signed zeros: a device that flushes them compares them as zeros. -/
def subnormal32 (i : Nat) : Float32 :=
  match i % 7 with
  | 0 => Float32.ofBits 0x00000001
  | 1 => Float32.ofBits (0x00000003 + (i % 13).toUInt32)
  | 2 => -0.0
  | 3 => Float32.ofBits 0x80000005
  | 4 => 0.0
  | 5 => Float32.ofBits (0x007ffff0 - (i % 11).toUInt32)
  | _ => Float32.ofBits 0x00000002

def subnormal64 (i : Nat) : Float :=
  match i % 7 with
  | 0 => Float.ofBits 1
  | 1 => Float.ofBits (3 + (i % 13).toUInt64)
  | 2 => -0.0
  | 3 => Float.ofBits 0x8000000000000005
  | 4 => 0.0
  | 5 => Float.ofBits (0x000ffffffffffff0 - (i % 11).toUInt64)
  | _ => Float.ofBits 2

def maxData32D (kind n : Nat) : Float32^[n + 1] :=
  if kind == 4 then Tensor.ofFn fun i => subnormal32 (i.val * 31 + 7) else maxData32 kind n

def maxData64D (kind n : Nat) : Float^[n + 1] :=
  if kind == 4 then Tensor.ofFn fun i => subnormal64 (i.val * 31 + 7) else maxData64 kind n

def kindName : Nat → String
  | 0 => "signed zeros" | 1 => "NaNs among signed zeros" | 2 => "floats of every kind" | 3 => "-inf only"
  | _ => "subnormals and signed zeros"

def maxCases (fp64 : Bool) : List String := Id.run do
  let mut out : List String := []
  for kind in [0, 1, 2, 3, 4] do
    for n in [0, 63, 64, 4096, 32768, 100002, 1000002] do
      let x := maxData32D kind n
      let xD : CLFloat32^[n + 1] := Tensor.ofHost x
      let dmax : Float32 := OpenCLType.toHost xD.maxEntry
      let dmin : Float32 := OpenCLType.toHost xD.minEntry
      if dmax.toBits != (foldMax32 x).toBits then
        out := out ++ [s!"maxEntry CL Float32 ({kindName kind}, {n + 1}): {show32 dmax}, the left fold {show32 (foldMax32 x)}"]
      if dmin.toBits != (foldMin32 x).toBits then
        out := out ++ [s!"minEntry CL Float32 ({kindName kind}, {n + 1}): {show32 dmin}, the left fold {show32 (foldMin32 x)}"]
      if fp64 && n ≤ 100002 then
        let y := maxData64D kind n
        let yD : CLFloat64^[n + 1] := Tensor.ofHost y
        let emax : Float := OpenCLType.toHost yD.maxEntry
        let emin : Float := OpenCLType.toHost yD.minEntry
        if emax.toBits != (foldMax64 y).toBits then
          out := out ++ [s!"maxEntry CL Float64 ({kindName kind}, {n + 1}): {show64 emax}, the left fold {show64 (foldMax64 y)}"]
        if emin.toBits != (foldMin64 y).toBits then
          out := out ++ [s!"minEntry CL Float64 ({kindName kind}, {n + 1}): {show64 emin}, the left fold {show64 (foldMin64 y)}"]
  return out

/-! ### The rounding law of the fused complex product, at cancelling terms -/

/-- An integer of at most 2^20 in magnitude, of the sign and size given by `i`. -/
def zint (i : Nat) : Int := ((i * 2654435761 + 12345) % 2097151 : Nat) - 1048575

/-- A Gaussian integer `(a, b)` as an exact `Complex32` (both parts below `2^21`: exact at 24 bits). -/
def cz32 (a b : Int) : Complex32 := ⟨Float32.ofInt a, Float32.ofInt b⟩

/-- The bound of `cgemmNewFused_error_le` without its underflow terms (no product here is near the underflow), for
`N` terms at unit roundoff `u`: `((1 + u)(1 + √2 γ₂)(1 + √2 γ_{N+1}) - 1) Σ |a_k| |b_k|` with `α = 1`. -/
def cboundFactor (u : Float) (N : Nat) : Float :=
  let gamma (k : Nat) : Float := (Float.ofNat k * u) / (1 - Float.ofNat k * u)
  (1 + u) * (1 + Float.sqrt 2 * gamma 2) * (1 + Float.sqrt 2 * gamma (N + 1)) - 1

/-- `C = A B` of `I x K` by `K x J` Gaussian-integer matrices whose rows of `A` nearly cancel against the columns
of `B` (each row of `A` is `v + r`, each column of `B` is `w` with `v · w = 0` up to the small `r`), on the device
(`deviceCxLanes32`, fused sums) and exactly in integers: the error of each entry against the rounding law. -/
def cgemmBound (I J Kd : Nat) : Outcome := Id.run do
  let aI (i k : Nat) : Int × Int :=
    let base := if k % 2 == 0 then (zint (k + 1), zint (k + 2)) else (zint (k), -(zint (k + 1)))
    (base.1 + (zint (i * 977 + k) % 7), base.2 - (zint (i * 31 + k * 3) % 5))
  let bI (k j : Nat) : Int × Int :=
    -- column `j` pairs consecutive `k`: the products of the two terms cancel
    if k % 2 == 0 then (zint (k + 1 + j), zint (k + 2 + j) % 3) else (zint (k + j), zint (k + 1 + j) % 3)
  let a : Complex32^[(h(I).prod h(Kd)).numel] := vecOf (fun e => let p := aI (e / Kd) (e % Kd); cz32 p.1 p.2) _
  let b : Complex32^[(h(Kd).prod h(J)).numel] := vecOf (fun e => let p := bI (e / J) (e % J); cz32 p.1 p.2) _
  let aD : CLComplex32^[(h(I).prod h(Kd)).numel] := Tensor.ofHost a
  let bD : CLComplex32^[(h(Kd).prod h(J)).numel] := Tensor.ofHost b
  let one : CLComplex32 := OpenCLType.toDevice (⟨1, 0⟩ : Complex32)
  let cD := deviceCxLanes32.tensorGemmNew false false one aD (Layout.rowMajor (h(I).prod h(Kd))).unitBatch
    bD (Layout.rowMajor (h(Kd).prod h(J))).unitBatch
  let c : Complex32^[_] := Tensor.toHost cD
  let u : Float := Float.ofScientific 1 true 0 / 16777216.0
  let fac := cboundFactor u Kd
  let mut worst : Float := 0
  let mut worstAt := ""
  for i in [0:I] do
    for j in [0:J] do
      let mut sr : Int := 0
      let mut si : Int := 0
      let mut absSum : Float := 0
      for k in [0:Kd] do
        let (ar, ai) := aI i k
        let (br, bi) := bI k j
        sr := sr + ar * br - ai * bi
        si := si + ar * bi + ai * br
        absSum := absSum + Float.sqrt (Float.ofInt ar ^ 2 + Float.ofInt ai ^ 2) * Float.sqrt (Float.ofInt br ^ 2 + Float.ofInt bi ^ 2)
      let z := c.data.getD (i * J + j) ⟨0, 0⟩
      -- the error, exact: the entries are integers times a power of two, the exact sum an integer
      let er := z.re.toFloat - Float.ofInt sr
      let ei := z.im.toFloat - Float.ofInt si
      let err := Float.sqrt (er * er + ei * ei)
      let bound := fac * absSum * 1.0001
      let ratio := if bound == 0 then (if err == 0 then 0 else 1e300) else err / bound
      if ratio > worst then
        worst := ratio
        worstAt := s!"({i}, {j}): error {err}, bound {bound}, exact ({sr}, {si}), device ({z.re}, {z.im})"
  if worst ≤ 1 then return .holds s!"{I}x{J}x{Kd}: the largest error is {worst} of the bound, at {worstAt}"
  else return .refuted s!"{I}x{J}x{Kd}: an error {worst} times the bound of cgemmNewFused_error_le, at {worstAt}"

/-! ### Copies -/

/-- A NaN with the payload `p`, and other bit patterns, as `Float32`. -/
def payload32 (i : Nat) : Float32 :=
  match i % 5 with
  | 0 => Float32.ofBits (0x7f800001 + (i % 4093).toUInt32)
  | 1 => Float32.ofBits (0xffc00000 + (i % 1021).toUInt32)
  | 2 => Float32.ofBits ((i * 2654435761).toUInt32)
  | 3 => Float32.ofBits (0x00000001 + (i % 17).toUInt32)
  | _ => -0.0

/-- The raw bytes of a float, as the compiled code stores it (`memcpy`: the payload of a NaN kept). -/
def raw32 (x : Float32) : Nat := Storage.compiledBytes32 x

/-- The entries of two host tensors that differ: by `toBits`, or by their raw bytes. -/
def diffs {m : Nat} (a b : Float32^[m]) (what : String) : List String :=
  let bad := (List.range m).filter fun i => (a.data.getD i 0).toBits != (b.data.getD i 0).toBits
  let badRaw := (List.range m).filter fun i => raw32 (a.data.getD i 0) != raw32 (b.data.getD i 0)
  (if bad.isEmpty then [] else [s!"{what}: {bad.length} entries differ by toBits, first at {bad.take 3}"]) ++
  (if badRaw.isEmpty || !bad.isEmpty then [] else
    [s!"{what}: {badRaw.length} entries differ in their raw bytes only (NaN payloads), first at {badRaw.take 3}: \
      device {hex (raw32 (a.data.getD (badRaw.headD 0) 0))}, host {hex (raw32 (b.data.getD (badRaw.headD 0) 0))}"])

/-- A transposing copy: `r x c` entries read through the column-major layout, written row-major into a destination
with `off` entries before and after. -/
def transposeCase (r c off : Nat) : List String :=
  let n := (h(r).prod h(c)).numel
  let src : Float32^[n] := vecOf payload32 n
  let dst : Float32^[off + n + off] := vecOf (fun i => payload32 (i + 3)) (off + n + off)
  let dmap : Layout (h(r).prod h(c)) h(off + n + off) :=
    (FinHTupleMap.contiguous1D (len := n) (n := off + n + off) off (by omega)).comp (Layout.rowMajor (h(r).prod h(c)))
  let hd : dmap.Injective := FinHTupleMap.Lemmas.injective_comp _ _
    (FinHTupleMap.Lemmas.injective_contiguous1D _ _) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
  let host := TensorType.copySlice (Ks := Buffer Float32) src (Layout.colMajor (h(r).prod h(c))) dst dmap hd
  let dev : CLFloat32^[off + n + off] := TensorType.copySlice (Ks := CLBuffer Float32) (Tensor.ofHost src)
    (Layout.colMajor (h(r).prod h(c))) (Tensor.ofHost dst) dmap hd
  diffs (Tensor.toHost dev) host s!"copySlice {r} x {c} transposed, offset {off}"

/-- A copy of `n` consecutive entries from position `so` to position `dO`. -/
def contiguousCase (n so dO : Nat) : List String :=
  let src : Float32^[so + n] := vecOf payload32 (so + n)
  let dst : Float32^[dO + n + 5] := vecOf (fun i => payload32 (i + 3)) (dO + n + 5)
  let smap : Layout h(n) h(so + n) := FinHTupleMap.contiguous1D so (by omega)
  let dmap : Layout h(n) h(dO + n + 5) := FinHTupleMap.contiguous1D dO (by omega)
  let hd : dmap.Injective := FinHTupleMap.Lemmas.injective_contiguous1D _ _
  let host := TensorType.copySlice (Ks := Buffer Float32) src smap dst dmap hd
  let dev : CLFloat32^[dO + n + 5] := TensorType.copySlice (Ks := CLBuffer Float32) (Tensor.ofHost src) smap
    (Tensor.ofHost dst) dmap hd
  diffs (Tensor.toHost dev) host s!"copySlice of {n} from {so} to {dO}"

def copies (_ : Unit) : Outcome :=
  let bad := ([(0, 0, 0), (1, 3, 1), (63, 1, 2), (64, 0, 0), (65, 7, 5), (4095, 1, 0), (4097, 3, 1), (100003, 2, 9)].map
      fun (n, so, dO) => contiguousCase n so dO).flatten ++
    ([(1, 1, 0), (7, 9, 1), (8, 8, 0), (5, 13, 3), (63, 65, 2), (1, 4097, 1), (300, 301, 4)].map
      fun (r, c, off) => transposeCase r c off).flatten
  if bad.isEmpty then .holds "8 contiguous and 7 transposing copies, bit for bit and byte for byte"
  else .refuted s!"{bad.take 3}"

def mk (loc name : String) (layer : Layer) (gap : Gap) (doc : String) (run : Unit → IO Outcome)
    (target : Target := target% KernelLang.launchCL) (breaks : Lean.Name := theorem% KernelLang.KernelOps.launch_eq)
    (certified : Option String := none) : Test :=
  { name := s!"device/port/{name}", target, breaks := some breaks, layer, gap, doc, run, loc, certified }

/-- A test against the semantics in a process without the JIT (the runner allows the semantics): `device/inner/port/<name>`. -/
def interpreted (name : String) (_ : Unit) : IO Outcome :=
  Tuning.inChild s!"device/inner/port/{name}" #[("NUMLEAN_JIT", some "off"), ("NUMLEAN_ALLOW_SEMANTICS", some "1")]

/-- The comparison `run`, refused in a process where the host has the JIT. -/
def withoutJit (run : Unit → IO Outcome) (_ : Unit) : IO Outcome := do
  if jitWorks () then return .error "the host runs the JIT" else run ()

def hidden : List Test :=
  let inner (name : String) (run : Unit → IO Outcome) : Test :=
    { name := s!"device/inner/port/{name}", target := target% KernelLang.launchCL, breaks := none, layer := .claimed,
      gap := Gaps.deviceText, doc := "The device against the semantics in this process.", run := withoutJit run, loc := here% }
  [inner "ring32" fun _ => return ring32 (),
   inner "ring64" fun _ => return ring64 (),
   inner "complex32" fun _ => return cx32 (),
   inner "complex64" fun _ => return cx64 (),
   inner "map-sum" mapSums]

def tests : List Test := [
  mk here% "ring32" .claimed Gaps.deviceText
    "Every method of deviceRingOps32 (tensorRingOpsByLanes: sums and dots by lanes of 1 to 100003 entries, gemmNew \
    of 1, 24^3, 64^3, 130 x 66 x 33, 128^3 and 256 x 128 x 64 (the pipelined product gemmPipe with the exact loads), \
    gemvNew of 7 x 33 to 1000 x 64 (the lanes by the shape)) against the same function at Float32 on the host, \
    evaluated by the interpreter of the semantics (NUMLEAN_JIT=off): the value is fixed by the kernels, whatever the order of the sums."
    (target := trusted% KernelLang.deviceRingOps32 "launches of generated kernels") (interpreted "ring32"),
  mk here% "ring64" .claimed Gaps.deviceText "The same for deviceRingOps64 (tensorRingOpsByLanes with the table of Float64)."
    (target := trusted% KernelLang.deviceRingOps64 "launches of generated kernels") fun _ => do
    if ← hasFp64 then interpreted "ring64" () else return .skipped "no fp64",
  mk here% "complex32" .claimed Gaps.deviceText
    "Every method of deviceCxLanes32 (Cx.tensorRingOpsLanes with fused sums: the register-blocked complex product with \
    fused sums, cgemmRegBF, Cx.fusedDot) against the same function at Complex32 on the host."
    (target := trusted% KernelLang.deviceCxLanes32 "launches of generated kernels") (interpreted "complex32"),
  mk here% "complex64" .claimed Gaps.deviceText "The same for deviceCxLanes64 (Cx.tensorRingOpsLanes with the table of Complex64)."
    (target := trusted% KernelLang.deviceCxLanes64 "launches of generated kernels") fun _ => do
    if ← hasFp64 then interpreted "complex64" () else return .skipped "no fp64",
  mk here% "map-sum" .claimed Gaps.deviceText
    "x.mapSum (fun v => v * v + 0.5) on the device (Ops.mapSumByLanes with the tree at the loads, reduceGroups n \
    groups) of 1 to 200003 entries, against Ops.mapSumByLanes at Float32 (Float64) on the host."
    (target := trusted% CLKernel.Lemmas.tensorMapSum_eq32 "the value of the instance") (interpreted "map-sum"),
  mk here% "map-max" .exactCore Gaps.deviceText
    "maxEntry and minEntry on the device (Ops.mapMaxSeg2, the fold by segments, exactly the left fold because ROps.max \
    is associative on the device scalars) of 1 to 10^6 + 3 entries of signed zeros, NaNs among signed zeros, \
    subnormals among signed zeros (a device that flushes them compares them equal), floats of every kind and -inf, \
    against the left fold of ROps.max on the host."
    (target := trusted% CLKernel.Lemmas.tensorMapMax_eq_foldl32 "the maximum by segments")
    (breaks := ``CLKernel.Lemmas.tensorMapMax_eq_foldl32) fun _ => do
    let fp64 ← hasFp64
    let bad := maxCases fp64
    return if bad.isEmpty then
        .holds s!"5 kinds of data, 7 sizes, {if fp64 then "Float32 and Float64" else "Float32 only (the device has no fp64)"}, bit for bit"
      else .refuted s!"{bad.length} cases: {bad.take 3}",
  mk here% "cgemm-bound" .lawful Gaps.deviceText
    "The fused complex product of deviceCxLanes32 (C = A B of Gaussian integers below 2^21 whose terms cancel in \
    pairs) against the exact product in integers: the error of every entry against the bound of \
    Ops.Lemmas.cgemmNewFused_error_le (without its underflow terms)."
    (target := trusted% KernelLang.deviceCxLanes32 "launches of generated kernels")
    (breaks := ``Ops.Lemmas.cgemmNewFused_error_le) fun _ => do
    let os := [cgemmBound 16 16 64, cgemmBound 64 64 256, cgemmBound 130 70 33]
    match os.find? (· matches .refuted _) with
    | some o => return o
    | none => return .holds ("; ".intercalate (os.map fun o => (o.detail.take 120).toString)),
  mk here% "copies" .plumbing Gaps.deviceText
    "TensorType.copySlice of CL Float32 (NumLean's kernels since NumLeanOpenCL df81886, the global size rounded up to \
    a multiple of 64 behind the guard of the kernel) of 0 to 100003 consecutive entries and transposing copies of \
    1 x 1 to 300 x 301, into destinations with entries before and after, of NaNs with payloads and other bit \
    patterns, against the host's TensorType: by toBits and by the raw bytes."
    (target := trusted% KernelLang.launchCL "the copies of the device TensorType")
    (breaks := ``TensorType.getElem_copySlice) fun _ => do
    return copies ()]

end NumLeanNativeFalse.DevicePort
