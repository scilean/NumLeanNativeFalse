import NumLeanNativeFalse.Util

/-!
# The tuning tables, and the dispatches that are equal to NumLean's loops

The host's tensor algebra and its exact data movement dispatch between NumLean's generic loops and the compiled
kernels by the tables `Host.Tuning.current` (gap `tuning-tables`): an `initialize`, read from
`NUMLEAN_TUNING_HOST` or `NUMLEAN_TUNING` when a program starts, and when the interpreter of Lean loads the
library. For the logic it is one opaque constant.

* **Two settings, one constant** (`tuning/two-settings/*`): the same call of the instance `TensorRingOps (Buffer
  Float64) Float64` (a dot product of 1000 entries, a `24 x 24 x 24` product) in two processes, one with a table that
  sends it to the generic loop, one with a table that sends it to the compiled kernel. The real instances promise
  only the rounding laws, so either value is lawful; but a value is a value of one term, and two modules elaborated
  under the two settings prove two values of it by `native_decide` (`Certified/TuningGeneric.lean`,
  `TuningKernel.lean`, `TuningFalse.lean`).
* **Dispatches that are equal to the loops** (`tuning/exact/*`): the complex tensor algebra
  (`Host.Cx.tensorRingOpsAuto32`, `…64`), the ordered scatter-add and the copies (`Host.tensorScatterAddOpsAuto32`,
  `Host.tensorTypeAuto32`, …) are attached by `@[csimp]` with the proof that they are NumLean's generic instance.
  Under the default tables and under a table that sends every call to the compiled kernels, they must give the
  generic instance's bits.
* **`#eval` against the compiled program** (`tuning/eval-vs-compiled`): the values above, computed by the
  interpreter of Lean when this module is elaborated (`atBuild%`), against the same in the runner.

A test that needs a setting runs in a process of its own (`inChild`): the runner with `--child <inner test>` and
the variable set. The inner tests are not in the list of tests (`hidden`).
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

/-- The inner test `name` under the generic table, the kernel table and the default (no variable). -/
def under (name : String) (setting : String) : IO Outcome := do
  let env : Array (String × Option String) ← match setting with
    | "generic" => pure #[("NUMLEAN_TUNING_HOST", some (← tableFile false).toString)]
    | "kernel" => pure #[("NUMLEAN_TUNING_HOST", some (← tableFile true).toString)]
    | _ => pure #[("NUMLEAN_TUNING_HOST", some "default"), ("NUMLEAN_TUNING", some "default")]
  inChild name env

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

/-- The ordered scatter-add of `n` entries into one place, by the instance and by the generic loop. -/
def scatterProbe (n : Nat) : List (String × UInt64) :=
  let src32 : Float32^[n] := vecOf (fun i => (num i).toFloat32) n
  let dst32 : Float32^[7] := vecOf (fun i => (num (i + 100)).toFloat32) 7
  let src64 : Float64^[n] := vecOf num n
  let dst64 : Float64^[7] := vecOf (fun i => num (i + 100)) 7
  let h32 (t : Float32^[7]) : UInt64 := (List.finRange 7).foldl (fun h i => mixHash h t[i].toBits.toUInt64) 0
  let h64 (t : Float64^[7]) : UInt64 := (List.finRange 7).foldl (fun h i => mixHash h t[i].toBits) 0
  [("f32 instance", h32 (TensorScatterAddOps.tensorScatterAdd (Ks := Buffer Float32) src32 (Layout.id h(n)) dst32 (toSeven n))),
   ("f32 generic", h32 (ArrayType.tensorScatterAdd (Ks := Buffer Float32) src32 (Layout.id h(n)) dst32 (toSeven n))),
   ("f64 instance", h64 (TensorScatterAddOps.tensorScatterAdd (Ks := Buffer Float64) src64 (Layout.id h(n)) dst64 (toSeven n))),
   ("f64 generic", h64 (ArrayType.tensorScatterAdd (Ks := Buffer Float64) src64 (Layout.id h(n)) dst64 (toSeven n)))]

/-! ### The tests -/

/-- The inner test: every method of the four instances against the generic instance, bit for bit for the complex
ones (equal by `@[csimp]` theorems), the values of the real ones reported. -/
def exactInner (_ : Unit) : IO Outcome := do
  let gC32 := probe (instTensorRingOpsOfArrayType : TensorRingOps (Buffer Complex32) Complex32) cnum32 bits32c
  let iC32 := probe instC32 cnum32 bits32c
  let gC64 := probe (instTensorRingOpsOfArrayType : TensorRingOps (Buffer Complex64) Complex64) cnum64 bits64c
  let iC64 := probe instC64 cnum64 bits64c
  let bad := ((gC32.zip iC32).filter (fun (a, b) => a.2 != b.2)).map (fun (a, _) => s!"Complex32 {a.1}") ++
    ((gC64.zip iC64).filter (fun (a, b) => a.2 != b.2)).map (fun (a, _) => s!"Complex64 {a.1}")
  let sc := scatterProbe 5000 ++ scatterProbe 50
  let badS := (if sc[0]!.2 != sc[1]!.2 then ["Float32 scatter-add of 5000"] else []) ++
    (if sc[2]!.2 != sc[3]!.2 then ["Float64 scatter-add of 5000"] else []) ++
    (if sc[4]!.2 != sc[5]!.2 then ["Float32 scatter-add of 50"] else []) ++
    (if sc[6]!.2 != sc[7]!.2 then ["Float64 scatter-add of 50"] else [])
  let all := bad ++ badS
  if all.isEmpty then return .holds s!"{gC32.length * 2} complex methods and 4 scatter-adds equal to the generic loops"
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
  mk here% "inner/exact" Gaps.tuningTables .exactCore (target% KernelLang.Host.Compiled.store) none
    "The complex instances and the ordered scatter-add against the generic instance, in this process's tables." exactInner,
  mk here% "inner/real" Gaps.tuningTables .lawful (target% KernelLang.Host.Compiled.store) none
    "The values of the real instances in this process's tables." realInner]

def tests : List Test := [
  mk here% "two-settings/f64" Gaps.tuningTables .plumbing
    (trusted% KernelLang.Host.Tuning.current "an initialize, opaque for the logic") none
    "Every method of TensorRingOps (Buffer Float64) Float64 and of Float32 (a sum and a dot of 1000 entries, axpy, \
    scal, mul, gemv and gemm of 24 x 24 x 24) in two processes: one whose NUMLEAN_TUNING_HOST sends every call to the \
    generic loop, one that sends every call to the compiled kernels. Lawful either way; but Host.Tuning.current is \
    one constant for the logic, so two values of one call are two values of one term."
    (certified := some "Certified.TuningFalse") fun _ => do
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
  mk here% "exact/default-tables" Gaps.tuningTables .exactCore
    (trusted% KernelLang.Host.Cx.tensorRingOpsAuto32 "the code of the complex instance, @[csimp]")
    (some ``Lemmas.instTensorRingOpsBufferComplex32_eq_code)
    "Every method of the complex instances (Complex32, Complex64; 1000 entries, 24 x 24 matrices) and the ordered \
    scatter-add of Float32 and Float64 (duplicates into 7 places) under the default tables, against NumLean's \
    generic instance: they are attached by @[csimp] theorems that say they are it, so the bits must be equal." fun _ =>
    under "tuning/inner/exact" "default",
  mk here% "exact/kernel-tables" Gaps.tuningTables .exactCore
    (trusted% KernelLang.Host.Cx.tensorRingOpsAuto32 "the code of the complex instance, @[csimp]")
    (some ``Lemmas.instTensorRingOpsBufferComplex32_eq_code)
    "The same with a tuning file that sends every call of every method to the compiled kernels (every entry 0:1)." fun _ =>
    under "tuning/inner/exact" "kernel",
  mk here% "exact/generic-tables" Gaps.tuningTables .exactCore
    (trusted% KernelLang.Host.Cx.tensorRingOpsAuto32 "the code of the complex instance, @[csimp]")
    (some ``Lemmas.instTensorRingOpsBufferComplex32_eq_code)
    "The same with a tuning file that sends every call to the generic loops." fun _ =>
    under "tuning/inner/exact" "generic",
  mk here% "eval-vs-compiled" Gaps.tuningTables .plumbing
    (trusted% KernelLang.Host.Tuning.current "an initialize, opaque for the logic") none
    "The dot product of 1000 entries and every method at Float64 and Complex32, computed by the interpreter of Lean \
    when this module was elaborated (atBuild%: the library's compiled code, through the precompiled shared library) \
    against the same in the runner, both under the default tables of their process." fun _ => do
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

/-- The inner test: shared operands under this process's tables. -/
def sharedInner (_ : Unit) : IO Outcome := do
  let bad := (sharedChanged inst32 (fun i => (num i).toFloat32) (·.toBits.toUInt64)).map ("Float32 " ++ ·) ++
    (sharedChanged inst64 num Float.toBits).map ("Float64 " ++ ·) ++
    (sharedChanged instC32 cnum32 bits32c).map ("Complex32 " ++ ·) ++
    (sharedChanged instC64 cnum64 bits64c).map ("Complex64 " ++ ·)
  if bad.isEmpty then return .holds "axpy, scal, mul, gemv of four scalars: every shared operand kept its values"
  else return .refuted s!"an operand still in use changed: {bad}"

def hidden : List Test := [
  { name := "in-place/inner/shared", loc := here%, target := target% KernelLang.Host.Compiled.store,
    breaks := none, layer := .plumbing, gap := Gaps.printedC,
    doc := "Shared operands of the updates, in this process's tables.", run := sharedInner }]

def tests : List Test := [
  { name := "in-place/shared-operand", loc := here%, target := target% KernelLang.Host.Compiled.store,
    breaks := some ``Host.Compiled.Lemmas.runAt_eq, layer := .plumbing, gap := Gaps.printedC,
    doc := "axpy, scal, mul and gemv (with beta) of the four host instances on an operand that the caller reads \
      again, with every call sent to the compiled kernels (a tuning file) and under the default tables: a compiled \
      update writes into the buffer of its operand only when it holds it alone, so the operand must keep its values.",
    run := fun _ => do
      let k ← under "in-place/inner/shared" "kernel"
      let d ← under "in-place/inner/shared" "default"
      return cases [("kernel tables", k), ("default tables", d)] }]

end NumLeanNativeFalse.Alias
