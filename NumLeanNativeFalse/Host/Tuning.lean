import NumLeanNativeFalse.Util

/-!
# The dispatches of the host that are equal to NumLean's loops, under the settings of a process

The host's tensor algebra and its exact data movement dispatch between NumLean's generic loops and the compiled
kernels by the tables `Host.Tuning.current` (gap `tuning-tables`). Up to NumLean `914bfce7` they were an
`initialize`, read from `NUMLEAN_TUNING_HOST` when a program started: one constant with two values, and a proof of
`False` by two modules elaborated under two settings. **Now they are a literal of the build**, so no setting of a
process reaches them:

* **The setting that is ignored** (`tuning/two-settings/f64`): every method of the real instances in two processes
  whose `NUMLEAN_TUNING_HOST` names two opposite tables: the same bits.
* **Dispatches that are equal to the loops** (`tuning/exact/*`): the complex tensor algebra
  (`Host.Cx.tensorRingOpsAuto32`, `…64`), the ordered scatter-add and the copies are attached by `@[csimp]` with the
  proof that they are NumLean's generic instance. The instance, and the compiled kernels called with no floor at all
  (`Host.Cx.tensorRingOps32`, `scatterAddAuto … 0`), must give the generic instance's bits.
* **`#eval` against the compiled program** (`tuning/eval-vs-compiled`): the values above, computed by the
  interpreter of Lean when this module is elaborated (`atBuild%`), against the same in the runner.

A test that needs a setting runs in a process of its own (`inChild`): the runner with `--child <inner test>` and
the variable set (`under`). The inner tests are not in the list of tests (`hidden`).
-/

namespace NumLeanNativeFalse.Tuning

open NumLean NumLean.Tensor NumLean.KernelLang Lean

/-! ### Tables -/

def precs : List String := ["f32", "f64", "c32", "c64"]
def ops : List String := ["sum", "axpy", "axpySelf", "scal", "dot", "mul", "gemv", "ger", "gemm", "gemvNew",
  "gemmNew", "scatterAdd", "copySlice", "gemmCols", "gemvRows", "realScal", "realAxpy", "map", "zip", "mapMax"]
def classes : List String := ["fast", "strided", "many", "other"]

/-- A tuning file whose every entry is `breaks` (`""`: the generic loop always; `"0:1"`: the compiled kernel
always). -/
def tableText (breaks : String) : String := Id.run do
  let mut out := "numlean-tuning 1\n"
  for p in precs do
    for o in ops do
      for c in classes do
        out := out ++ s!"{p} {o} {c}{if breaks.isEmpty then "" else " " ++ breaks}\n"
  return out

/-- The two tuning files, written into `tuning/` of the current directory (the files of the repository). -/
def tableFile (kernel : Bool) : IO System.FilePath := do
  let dir := (← IO.currentDir) / "tuning"
  IO.FS.createDirAll dir
  let f := dir / (if kernel then "kernel.txt" else "generic.txt")
  let text := tableText (if kernel then "0:1" else "")
  let same ← if ← f.pathExists then pure ((← IO.FS.readFile f) == text) else pure false
  unless same do IO.FS.writeFile f text
  return f

/-- **An inner test in a process of its own**, with the environment `env`: its outcome. -/
def inChild (name : String) (env : Array (String × Option String)) : IO Outcome := do
  let out ← IO.Process.output { cmd := (← IO.appPath).toString, args := #["--child", name], env }
  match (out.stdout.splitOn "\n").find? (·.startsWith outcomeMarker) with
  | some l =>
    match (Json.parse (l.drop outcomeMarker.length).toString).toOption.bind Outcome.ofJson? with
    | some o => return o
    | none => return .error s!"unreadable outcome of {name}: {l}"
  | none => return .error s!"{name}: no outcome (exit code {out.exitCode}); {(out.stderr.splitOn "\n").take 3}"

/-- The inner test `name` in a process with one of the settings a user has: `default` (every variable of NumLean
unset), `generic` and `kernel` (`NUMLEAN_TUNING_HOST` names the two tables above, which a program ignores),
`jit-off` (`NUMLEAN_JIT=off`), `serial` and `team` (`NUMLEAN_THREADS` is 1 and 7). -/
def under (name : String) (setting : String) : IO Outcome := do
  let clear : Array (String × Option String) := #[("NUMLEAN_TUNING_HOST", none), ("NUMLEAN_TUNING", none),
    ("NUMLEAN_JIT", none), ("NUMLEAN_THREADS", none)]
  let env : Array (String × Option String) ← match setting with
    | "generic" => pure #[("NUMLEAN_TUNING_HOST", some (← tableFile false).toString)]
    | "kernel" => pure #[("NUMLEAN_TUNING_HOST", some (← tableFile true).toString)]
    | "jit-off" => pure #[("NUMLEAN_JIT", some "off")]
    | "serial" => pure #[("NUMLEAN_THREADS", some "1")]
    | "team" => pure #[("NUMLEAN_THREADS", some "7")]
    | _ => pure #[]
  inChild name (clear ++ env)

/-! ### Operands -/

/-- A number that is not exactly representable, of both signs, of magnitudes from `10^-3` to `10^3`. -/
def num (i : Nat) : Float :=
  ((Float.ofNat ((i * 7919) % 1013) - 506.3) / 7.3) * Float.ofScientific 1 true (3 * ((i * 13) % 3))

def vecOf {K Ks : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] (f : Nat → K) (n : Nat) : K^[n] :=
  Tensor.ofFn fun i => f i.val

def cnum32 (i : Nat) : Complex32 := ⟨(num i).toFloat32, (num (i + 5)).toFloat32⟩
def cnum64 (i : Nat) : Complex64 := ⟨num i, num (i + 5)⟩

def bits32c (z : Complex32) : UInt64 := mixHash z.re.toBits.toUInt64 z.im.toBits.toUInt64
def bits64c (z : Complex64) : UInt64 := mixHash z.re.toBits z.im.toBits

/-- The layout of a `24 x 24` matrix in rows. -/
def mm : Layout (h(24).prod h(24)) h(576) := (Layout.rowMajor (h(24).prod h(24))).cast _ _

section
variable {K Ks : Type} [RingOps K] [Star K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]

/-- Every method of a tensor algebra on fixed operands, as a list of hashes of the bits of the results (`bits`). -/
def probe (A : TensorRingOps Ks K) (f : Nat → K) (bits : K → UInt64) : List (String × UInt64) :=
  let n := 1000
  let row : Layout h(n) h(n) := Layout.id h(n)
  let hrow : row.Injective := Layout.Lemmas.injective_id h(n)
  let x := vecOf f n
  let y := vecOf (fun i => f (i + 7)) n
  let hashT {m : Nat} (t : K^[m]) : UInt64 := (List.finRange m).foldl (fun h i => mixHash h (bits t[i])) 0
  let a : K := f 3
  let mat := vecOf (fun i => f (3 * i + 1)) 576
  let v := vecOf (fun i => f (i + 11)) 24
  let r24 : Layout h(24) h(24) := Layout.id h(24)
  let hr24 : r24.Injective := Layout.Lemmas.injective_id h(24)
  [("sum", bits (A.tensorSum x row)),
   ("dot", bits (A.tensorDot x row y row)),
   ("axpy", hashT (A.tensorAxpy a x row y row hrow)),
   ("scal", hashT (A.tensorScal a y row hrow)),
   ("mul", hashT (A.tensorMul x row y row hrow)),
   ("gemv", hashT (A.tensorGemv false a (some (f 9)) mat mm v r24 v r24 hr24)),
   ("gemvNew", hashT (A.tensorGemvNew false a mat mm v r24)),
   ("gemmNew", hashT (A.tensorGemmNew false false a mat mm.unitBatch mat mm.unitBatch))]

end

def showProbe (p : List (String × UInt64)) : String := " ".intercalate (p.map fun (k, v) => s!"{k}={hex v.toNat}")

/-- The instances (the code of each is the dispatch of the host). -/
abbrev inst64 : TensorRingOps (Buffer Float64) Float64 := inferInstance
abbrev inst32 : TensorRingOps (Buffer Float32) Float32 := inferInstance
abbrev instC32 : TensorRingOps (Buffer Complex32) Complex32 := inferInstance
abbrev instC64 : TensorRingOps (Buffer Complex64) Complex64 := inferInstance

/-- **The value the two-settings test is about**: the bits of the dot product of 1000 entries at `Float64` by the
instance. -/
def dotBits64 (_ : Unit) : UInt64 :=
  let row : Layout h(1000) h(1000) := Layout.id h(1000)
  (inst64.tensorDot (vecOf num 1000) row (vecOf (fun i => num (i + 7)) 1000) row).toBits

/-! ### The ordered scatter-add and the copies -/

/-- The destination of the entry `i` of a scatter-add into 7 places: duplicates in every place. -/
def toSeven (n : Nat) : Layout h(n) h(7) := FinHTupleMap.const h(n) h(7) h(3) (by simp)

/-- The ordered scatter-add of `n` entries into one place: by the generic loop, by the instance, and by the compiled
launch with no floor, on one thread and on a team of 7. -/
def scatterProbe (n : Nat) : List (String × UInt64 × List (String × UInt64)) :=
  let src32 : Float32^[n] := vecOf (fun i => (num i).toFloat32) n
  let dst32 : Float32^[7] := vecOf (fun i => (num (i + 100)).toFloat32) 7
  let src64 : Float64^[n] := vecOf num n
  let dst64 : Float64^[7] := vecOf (fun i => num (i + 100)) 7
  let h32 (t : Float32^[7]) : UInt64 := (List.finRange 7).foldl (fun h i => mixHash h t[i].toBits.toUInt64) 0
  let h64 (t : Float64^[7]) : UInt64 := (List.finRange 7).foldl (fun h i => mixHash h t[i].toBits) 0
  let k32 (team : Nat) := Host.scatterAddAuto scatterRedN.host32 0 src32 (Layout.id h(n)) dst32 (toSeven n) fun _ => team
  let k64 (team : Nat) := Host.scatterAddAuto scatterRedN.host64 0 src64 (Layout.id h(n)) dst64 (toSeven n) fun _ => team
  [(s!"Float32 scatter-add of {n}", h32 (ArrayType.tensorScatterAdd (Ks := Buffer Float32) src32 (Layout.id h(n)) dst32 (toSeven n)),
     [("instance", h32 (TensorScatterAddOps.tensorScatterAdd (Ks := Buffer Float32) src32 (Layout.id h(n)) dst32 (toSeven n))),
      ("compiled", h32 (k32 1)), ("compiled, a team of 7", h32 (k32 7))]),
   (s!"Float64 scatter-add of {n}", h64 (ArrayType.tensorScatterAdd (Ks := Buffer Float64) src64 (Layout.id h(n)) dst64 (toSeven n)),
     [("instance", h64 (TensorScatterAddOps.tensorScatterAdd (Ks := Buffer Float64) src64 (Layout.id h(n)) dst64 (toSeven n))),
      ("compiled", h64 (k64 1)), ("compiled, a team of 7", h64 (k64 7))])]

/-! ### The tests -/

/-- The inner test: every method of the complex instances and of their compiled kernels (no floor) against the
generic instance, bit for bit, and the ordered scatter-adds. -/
def exactInner (_ : Unit) : IO Outcome := do
  let gC32 := probe (instTensorRingOpsOfArrayType : TensorRingOps (Buffer Complex32) Complex32) cnum32 bits32c
  let gC64 := probe (instTensorRingOpsOfArrayType : TensorRingOps (Buffer Complex64) Complex64) cnum64 bits64c
  let differ (what : String) (g p : List (String × UInt64)) : List String :=
    ((g.zip p).filter (fun (a, b) => a.2 != b.2)).map (fun (a, _) => s!"{what} {a.1}")
  let bad := differ "Complex32" gC32 (probe instC32 cnum32 bits32c) ++
    differ "Complex64" gC64 (probe instC64 cnum64 bits64c) ++
    differ "Complex32, compiled:" gC32 (probe Host.Cx.tensorRingOps32 cnum32 bits32c) ++
    differ "Complex64, compiled:" gC64 (probe Host.Cx.tensorRingOps64 cnum64 bits64c)
  let sc := scatterProbe 5000 ++ scatterProbe 50
  let badS := sc.flatMap fun (what, want, got) => (got.filter (·.2 != want)).map fun (g, _) => s!"{what}, {g}"
  let all := bad ++ badS
  if all.isEmpty then
    return .holds s!"{gC32.length * 4} complex results and {sc.length * 3} scatter-adds equal to the generic loops"
  else return .refuted s!"not the generic instance's bits: {all}"

/-- The inner test: the values of the real instances, reported. -/
def realInner (_ : Unit) : IO Outcome := do
  let r64 := probe inst64 num Float.toBits
  let r32 := probe inst32 (fun i => (num i).toFloat32) (·.toBits.toUInt64)
  return .holds s!"f64: {showProbe r64} | f32: {showProbe r32}"

/-- The value under `#eval`: computed when this module is elaborated. -/
def evalDot64 : UInt64 := ((atBuild% [("dot", dotBits64 ())]) : List (String × UInt64)).headD ("", 0) |>.2
def evalProbeC32 : List (String × UInt64) := atBuild% (probe instC32 cnum32 bits32c)
def evalProbe64 : List (String × UInt64) := atBuild% (probe inst64 num Float.toBits)

def mk (loc name : String) (gap : Gap) (layer : Layer) (target : Target) (breaks : Option Lean.Name) (doc : String)
    (run : Unit → IO Outcome) (certified : Option String := none) : Test :=
  { name := s!"tuning/{name}", target, breaks, layer, gap, doc, run, loc, certified }

/-- The inner tests, run by the tests below in processes of their own. -/
def hidden : List Test := [
  mk here% "inner/exact" Gaps.tuningTables .exactCore (target% KernelLang.Host.Compiled.trustedCall) none
    "The complex instances and the ordered scatter-add against the generic instance, in this process." exactInner,
  mk here% "inner/real" Gaps.tuningTables .lawful (target% KernelLang.Host.Compiled.trustedCall) none
    "The values of the real instances in this process." realInner]

def tests : List Test := [
  mk here% "two-settings/f64" Gaps.tuningTables .plumbing
    (target% KernelLang.Host.Compiled.trustedCall) none
    "Every method of TensorRingOps (Buffer Float64) Float64 and of Float32 (a sum and a dot of 1000 entries, axpy, \
    scal, mul, gemv and gemm of 24 x 24 x 24) in two processes: one whose NUMLEAN_TUNING_HOST sends every call to the \
    generic loop, one whose sends every call to the compiled kernels. Host.Tuning.current is one constant for the \
    logic: up to NumLean 914bfce7 a program read it from that variable and the two processes gave two values; now it \
    is a literal of the build and a program must ignore the variable." fun _ => do
    let g ← under "tuning/inner/real" "generic"
    let k ← under "tuning/inner/real" "kernel"
    match g, k with
    | .holds a, .holds b =>
      if a == b then return .holds s!"the same bits under both settings: {a.take 200}"
      else
        let pa := (a.splitOn " ").filter (·.contains '='); let pb := (b.splitOn " ").filter (·.contains '=')
        let diff := ((pa.zip pb).filter fun (x, y) => x != y).map (·.1.takeWhile (· != '='))
        return .refuted s!"one call, two values: {diff.length} of {pa.length} methods differ between the two \
          settings ({diff}); generic: {a.take 160}; kernel: {b.take 160}"
    | .holds _, o | o, _ => return .error s!"an inner run: {o.tag} {o.detail}",
  mk here% "exact" Gaps.tuningTables .exactCore
    (trusted% KernelLang.Host.Cx.tensorRingOpsAuto32 "the code of the complex instance, @[csimp]")
    (some ``Lemmas.instTensorRingOpsBufferComplex32_eq_code)
    "Every method of the complex instances (Complex32, Complex64; 1000 entries, 24 x 24 matrices) and of the compiled \
    kernels behind them called with no floor, and the ordered scatter-add of Float32 and Float64 (duplicates into 7 \
    places; the instance, the compiled launch with no floor on one thread and on a team of 7), against NumLean's \
    generic instance: they are attached by @[csimp] theorems that say they are it, so the bits must be equal. In \
    processes with the default settings, NUMLEAN_THREADS=1 and NUMLEAN_THREADS=7." fun _ => do
    return cases [("default", ← under "tuning/inner/exact" "default"), ("serial", ← under "tuning/inner/exact" "serial"),
      ("7 threads", ← under "tuning/inner/exact" "team")],
  mk here% "eval-vs-compiled" Gaps.tuningTables .plumbing
    (target% KernelLang.Host.Compiled.trustedCall) none
    "The dot product of 1000 entries and every method at Float64 and Complex32, computed by the interpreter of Lean \
    when this module was elaborated (atBuild%: the library's compiled code, through the precompiled shared library) \
    against the same in the runner." fun _ => do
    let now := dotBits64 ()
    let c32 := probe instC32 cnum32 bits32c
    let r64 := probe inst64 num Float.toBits
    let bad := (if now != evalDot64 then [s!"dot {hex evalDot64.toNat} at build, {hex now.toNat} now"] else []) ++
      (((evalProbeC32.zip c32).filter fun (a, b) => a.2 != b.2).map fun (a, _) => s!"Complex32 {a.1}") ++
      (((evalProbe64.zip r64).filter fun (a, b) => a.2 != b.2).map fun (a, _) => s!"Float64 {a.1}")
    if bad.isEmpty then return .holds s!"{1 + c32.length + r64.length} values agree"
    else return .refuted s!"the interpreter at build time and the compiled program differ: {bad}"]

end NumLeanNativeFalse.Tuning

namespace NumLeanNativeFalse.Alias

open NumLean NumLean.Tensor NumLean.KernelLang NumLeanNativeFalse.Tuning

/-- **An update whose operand is still used after it**: `axpy`, `scal`, `mul` and `gemv` with `beta` of a tensor
`y` that the caller reads again. The compiled code writes into the buffer of `y` only when nothing else holds it
(`lean_is_exclusive`); here something does, so `y` must keep its values. Returns the names of the methods after
which `y` changed. -/
def sharedChanged {K Ks : Type} [RingOps K] [Star K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
    (A : TensorRingOps Ks K) (f : Nat → K) (bits : K → UInt64) : List String :=
  let n := 1000
  let row : Layout h(n) h(n) := Layout.id h(n)
  let hrow : row.Injective := Layout.Lemmas.injective_id h(n)
  let x := vecOf f n
  let y := vecOf (fun i => f (i + 7)) n
  let hashT {m : Nat} (t : K^[m]) : UInt64 := (List.finRange m).foldl (fun h i => mixHash h (bits t[i])) 0
  -- after an update: the hash of `y`, with the update's result as a dependency (so that it is computed after it)
  let hashAfter {m m' : Nat} (r : K^[m']) (t : K^[m]) : UInt64 := if ArrayType.size r.data == 1234567 then 1 else hashT t
  -- the values of `y` from `f` itself: no expression shared with `y`
  let before : UInt64 := (List.range n).foldl (fun h i => mixHash h (bits (f (i + 7)))) 0
  let r1 := A.tensorAxpy (f 3) x row y row hrow
  let a1 := hashAfter r1 y
  let r2 := A.tensorScal (f 4) y row hrow
  let a2 := hashAfter r2 y
  let r3 := A.tensorMul x row y row hrow
  let a3 := hashAfter r3 y
  let mat := vecOf (fun i => f (3 * i + 1)) 576
  let v := vecOf (fun i => f (i + 11)) 24
  let r24 : Layout h(24) h(24) := Layout.id h(24)
  let w := vecOf (fun i => f (i + 13)) 24
  let wb : UInt64 := (List.range 24).foldl (fun h i => mixHash h (bits (f (i + 13)))) 0
  let r4 := A.tensorGemv false (f 5) (some (f 9)) mat mm v r24 w r24 (Layout.Lemmas.injective_id h(24))
  let a4 := hashAfter r4 w
  -- the results are used, so that nothing is dropped as dead code
  let used := hashT r1 + hashT r2 + hashT r3 + hashT r4
  (if a1 != before then ["axpy"] else []) ++ (if a2 != before then ["scal"] else []) ++
    (if a3 != before then ["mul"] else []) ++ (if a4 != wb then ["gemv"] else []) ++
    (if used == 0 then ["(no result)"] else [])

/-- Shared operands: the four instances, and the compiled kernels behind them with no floor. -/
def shared (_ : Unit) : IO Outcome := do
  let f32 := fun i => (num i).toFloat32
  let b32 : Float32 → UInt64 := (·.toBits.toUInt64)
  let bad := (sharedChanged inst32 f32 b32).map ("Float32 " ++ ·) ++
    (sharedChanged inst64 num Float.toBits).map ("Float64 " ++ ·) ++
    (sharedChanged instC32 cnum32 bits32c).map ("Complex32 " ++ ·) ++
    (sharedChanged instC64 cnum64 bits64c).map ("Complex64 " ++ ·) ++
    (sharedChanged (Host.tensorRingOps Host.realCodes32) f32 b32).map ("Float32, compiled: " ++ ·) ++
    (sharedChanged (Host.tensorRingOps Host.realCodes64) num Float.toBits).map ("Float64, compiled: " ++ ·) ++
    (sharedChanged Host.Cx.tensorRingOps32 cnum32 bits32c).map ("Complex32, compiled: " ++ ·) ++
    (sharedChanged Host.Cx.tensorRingOps64 cnum64 bits64c).map ("Complex64, compiled: " ++ ·)
  if bad.isEmpty then
    return .holds "axpy, scal, mul, gemv of four scalars, two codes each: every shared operand kept its values"
  else return .refuted s!"an operand still in use changed: {bad}"

def tests : List Test := [
  { name := "in-place/shared-operand", loc := here%, target := target% KernelLang.Host.Compiled.trustedCall,
    breaks := some ``Host.Compiled.Lemmas.runAt_eq, layer := .plumbing, gap := Gaps.printedC,
    doc := "axpy, scal, mul and gemv (with beta) of the four host instances on an operand that the caller reads \
      again, by the instances and by the compiled kernels behind them with no floor: a compiled update writes into \
      the buffer of its operand only when it holds it alone, so the operand must keep its values.",
    run := shared }]

end NumLeanNativeFalse.Alias
