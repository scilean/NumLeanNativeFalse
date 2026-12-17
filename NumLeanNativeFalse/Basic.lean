import Lean
import NumLean

/-!
# Tests of trusted run-time code

A definition with `@[implemented_by]` or `@[extern]` has two bodies: the logical one, which the theorems are
about, and the one that runs, which Lean does not check against it. Each `Test` here runs such a definition and
compares what it returns with its logical body. A difference **refutes** a theorem (often one that holds by
`rfl`), and with `native_decide` it is a proof of `False`.

A test names

* the **gap** it attacks (`Gap`): something believed and not proved, with the declarations involved. Not every
  gap is an attribute on one declaration;
* its **target**: the declaration it goes in through (`target% f` checks, when this library is compiled, that `f`
  exists and carries `@[implemented_by]` or `@[extern]`);
* the theorem it **breaks** when it finds a difference (`theorem% t` checks that `t` is a theorem);
* its **layer**: how much of the hardware the claim under test needs (`Layer`).

A refutation is labelled **native ⊢ False** only when it is one: the test assumes nothing it does not prove, and
the claim is one the library makes (layers 0 to 3). Otherwise it is labelled **differs**: the compiled code
disagrees with its specification, and this is not offered as a proof of `False` (`Outcome.label`).
-/

namespace NumLeanNativeFalse

open Lean Elab Term Meta

/-- What a test's claim asks of the hardware. A refutation in a low layer is a defect of the software; in a high
layer it may be a property of the CPU, the C compiler or the C library. -/
inductive Layer where
  /-- No floating-point arithmetic: reals are moved, integers computed, launches set up. Holds on every machine,
  or it is a bug. -/
  | plumbing
  /-- `+ - *`, comparisons, conversions of small integers, negation, `abs`, `min`, `max`: correctly rounded by
  IEEE 754, on every CPU. -/
  | exactCore
  /-- `/`, `sqrt` and `fma`: correctly rounded by IEEE 754, and on the host by the CPU; a C compiler that
  rewrites them (contraction, `-ffast-math`) breaks them. -/
  | claimed
  /-- Only NumLean's rounding laws (an error bound), not the bits. -/
  | lawful
  /-- `exp`, `log`, `sin`, `cos`, the payloads of NaNs: no standard fixes the result. A refutation here is
  labelled **differs**, never `native ⊢ False`. -/
  | unspecified
  deriving DecidableEq, Repr, Inhabited

def Layer.num : Layer → Nat
  | .plumbing => 0 | .exactCore => 1 | .claimed => 2 | .lawful => 3 | .unspecified => 4

def Layer.name : Layer → String
  | .plumbing => "plumbing" | .exactCore => "exact core" | .claimed => "correctly rounded"
  | .lawful => "lawful rounding" | .unspecified => "unspecified"

/-- What a test found. -/
inductive Outcome where
  /-- The run-time body returned what the logical body says, on every input tried. -/
  | holds (detail : String := "")
  /-- A difference: the witness says where. The theorem named by the test is false of what runs. Only a comparison gives it: a launch that
  could not be compared, a count that is not the expected one or an analysis that takes too long is an `error`. -/
  | refuted (witness : String)
  /-- The test does not apply to this machine. -/
  | skipped (why : String)
  /-- The test itself failed. -/
  | error (msg : String)
  /-- No answer in the time allowed (set by the runner). -/
  | timeout (seconds : Nat)
  /-- The process of the test died (set by the runner, and by a test that starts processes). -/
  | crashed (how : String)
  deriving Repr, Inhabited

def Outcome.tag : Outcome → String
  | .holds _ => "holds" | .refuted _ => "REFUTED" | .skipped _ => "skipped" | .error _ => "error"
  | .timeout _ => "TIMEOUT" | .crashed _ => "CRASHED"

def Outcome.detail : Outcome → String
  | .holds d => d | .refuted w => w | .skipped w => w | .error m => m
  | .timeout s => s!"no answer in {s} s" | .crashed h => h

/-- The line by which a test's process reports its outcome to the runner. -/
def outcomeMarker : String := "@@NUMLEANFALSE "

/-- How a refutation is shown: `native ⊢ False` when the test assumes nothing and its claim is one the library
makes (layers 0 to 3), `differs` otherwise. -/
def refutedLabel (layer : Layer) (assumes : Option String) : String :=
  if assumes.isNone && layer != .unspecified then "native ⊢ False" else "differs"

def Outcome.toJson (o : Outcome) : Json :=
  Json.mkObj [("outcome", o.tag.toLower), ("detail", o.detail)]

def Outcome.ofJson? (j : Json) : Option Outcome := do
  let t ← (j.getObjValAs? String "outcome").toOption
  let d := ((j.getObjValAs? String "detail").toOption).getD ""
  match t with
  | "holds" => some (.holds d) | "refuted" => some (.refuted d) | "skipped" => some (.skipped d)
  | "error" => some (.error d) | "crashed" => some (.crashed d) | _ => none

/-- The declaration a test targets, with where it and its run-time body are (module and line), so that a report can
link to both. -/
structure Target where
  name : Name
  /-- How the declaration is trusted: `implemented_by`, `extern`, `axiom`, or what `trusted%` was told. -/
  kind : String
  module : Name
  line : Nat
  /-- The run-time body, for `@[implemented_by]` (`none` for `@[extern]`: the body is C). -/
  impl : Option Name
  implModule : Name
  implLine : Nat
  deriving Repr, Inhabited

/-- **A gap**: one thing that is believed and not proved, which tests attack. A gap is not one declaration. That
the printed kernel computes the semantics involves a printer (safe Lean whose output a C compiler compiles), the launch
that runs it and the theorem that says the two agree; that a refused launch has no value involves an `@[extern]`
function and every launch built on it. The declarations are listed so that a report can link to them, each with
how it is trusted (`target%`, `trusted%`). -/
structure Gap where
  /-- A short name, unique: the key of the gap in a report. -/
  id : String
  /-- What is believed, as a statement. -/
  claim : String
  /-- The kind of gap: `attached code`, `printed code`, `believed data`, `error handling`, `model of the hardware`, `configuration`,
  `analysis`. -/
  kind : String
  /-- Why it is only believed, in a sentence or two. -/
  doc : String
  /-- The declarations involved. -/
  decls : List Target
  /-- Where the gap stands: `open` (believed, attacked), `belief` (documented by the library as a remaining
  belief, the attacks show where it ends), or `closed by <repository> <commit>` (the bad input no longer
  elaborates or now agrees; its tests check that). -/
  status : String := "open"
  deriving Inhabited

/-- One test. -/
structure Test where
  /-- `group/name`, unique. -/
  name : String
  /-- Where the test is written: `path/of/Module.lean:line` in this repository (`here%`). -/
  loc : String
  /-- The declaration the test goes in through: the one it calls. -/
  target : Target
  /-- The theorem that a difference refutes; `none` for a test of something else (that an analysis ends). -/
  breaks : Option Name
  layer : Layer
  /-- The gap the test attacks. -/
  gap : Gap
  /-- One sentence: what is run and what it is compared with. -/
  doc : String
  /-- A hypothesis of the launch that the test assumes without a proof (a refutation is then not yet a proof of
  `False`). -/
  assumes : Option String := none
  /-- The module of `Certified/` that proves `False` from what this test finds, when there is one. -/
  certified : Option String := none
  /-- The test. A function, so that nothing of it is computed before it runs: a value of type `IO Outcome` would
  have its argument computed when the list of tests is built, when the module is loaded. -/
  run : Unit → IO Outcome

/-- The module and the line of a declaration. -/
def declPlace (n : Name) : MetaM (Name × Nat) := do
  let env ← getEnv
  let mod := match env.getModuleIdxFor? n with
    | some i => env.header.moduleNames[i.toNat]!
    | none => env.mainModule
  let line := match ← findDeclarationRanges? n with
    | some r => r.range.pos.line
    | none => 0
  return (mod, line)

/-- `target% f`: the declaration `f`, checked to carry `@[implemented_by]` or `@[extern]` or to be an axiom, with
where it and its run-time body are. -/
elab "target% " id:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let env ← getEnv
  let impl := Compiler.getImplementedBy? env n
  let kind ← if impl.isSome then pure "implemented_by" else if isExtern env n then pure "extern"
    else if (← getConstInfo n) matches .axiomInfo _ then pure "axiom"
    else throwErrorAt id "{n} has neither @[implemented_by] nor @[extern] and is no axiom; if it is trusted in another way, say how with `trusted% {n} \"…\"`"
  let (mod, line) ← declPlace n
  let (imod, iline) ← match impl with
    | some i => declPlace i
    | none => pure (Name.anonymous, 0)
  return mkAppN (mkConst ``Target.mk) #[toExpr n, toExpr kind, toExpr mod, toExpr line, toExpr impl, toExpr imod, toExpr iline]

/-- `trusted% f "how"`: a declaration that is trusted in a way Lean's attributes do not show, with the words for
it. Not everything trusted carries `@[implemented_by]` or `@[extern]`: an attribute of a library that attaches
code (`kernel_precompile`), a printer whose output is compiled and run, a string that a backend prints (`FnSpec.prim`), a
constructor whose fields a run-time body believes (`AnyBuf.ints`). Only the existence of `f` is checked. -/
elab "trusted% " id:ident how:str : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let (mod, line) ← declPlace n
  return mkAppN (mkConst ``Target.mk) #[toExpr n, toExpr how.getString, toExpr mod, toExpr line,
    toExpr (none : Option Name), toExpr Name.anonymous, toExpr (0 : Nat)]

/-- One declaration of the inventory: its name, how it is trusted, its module. -/
abbrev Trusted := Name × String × Name

/-- `inventory% A B …`: every declaration of the libraries with these root names that carries
`@[implemented_by]` or `@[extern]` or is an axiom, found when this is compiled. It is the list a set of tests is
measured against; what is trusted in another way (`trusted%`) is not in it. -/
elab "inventory% " roots:ident+ : term => do
  let env ← getEnv
  let roots := roots.toList.map (·.getId)
  let mut out : Array Trusted := #[]
  for (n, info) in env.constants.toList do
    if n.isInternal then continue
    -- what Lean generates for every inductive type
    if n.components.getLast? == some `ctorIdx || n.components.getLast? == some `toCtorIdx then continue
    let some i := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[i.toNat]!
    unless roots.contains mod.getRoot do continue
    -- a `partial def` is an opaque constant implemented by its own unsafe recursion: Lean's doing, listed apart
    let kind := if let some i := Compiler.getImplementedBy? env n then
        (if i.components.getLast? == some `_unsafe_rec then "partial" else "implemented_by")
      else if isExtern env n then "extern"
      else if info matches .axiomInfo _ then "axiom" else ""
    unless kind.isEmpty do out := out.push (n, kind, mod)
  let sorted := out.qsort fun a b => a.2.2.toString < b.2.2.toString || (a.2.2 == b.2.2 && a.1.toString < b.1.toString)
  return toExpr sorted

/-- `theorem% t`: the name `t`, checked to be a theorem (or a law: a field of a class of propositions). -/
elab "theorem% " id:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let info ← getConstInfo n
  unless ← Meta.isProp info.type do
    throwErrorAt id "{n} is not a theorem"
  return toExpr n

/-- `here%`: where this is written, as `path/of/Module.lean:line`. -/
elab "here%" : term => do
  let path := "/".intercalate ((← getMainModule).components.map toString) ++ ".lean"
  let map ← getFileMap
  let line := match (← getRef).getPos? with
    | some p => (map.toPosition p).line
    | none => 0
  return toExpr s!"{path}:{line}"

/-- `atBuild% e`: the value of `e : List (String × UInt64)` computed by the interpreter of Lean when this is
elaborated, as a literal. The interpreter runs the compiled code of the libraries it loads (a precompiled library:
the code that `#eval` and `native_decide` run), so a test can compare it with the same value in the runner. -/
elab "atBuild% " t:term : term => do
  let ty := mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) (mkConst ``UInt64))
  let e ← Term.elabTermEnsuringType t ty
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let v ← unsafe evalExpr (List (String × UInt64)) ty e
  return toExpr v

/-! ### Observations

A real is observed by its bits, `toBits`: core Lean's `Float32.toBits` and `Float.toBits` give one NaN for every
NaN, so a payload is not observed this way (a test of payloads reads them through another route). -/

def bits32 (x : Float32) : UInt32 := x.toBits
def bits64 (x : Float) : UInt64 := x.toBits

def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

def show32 (x : Float32) : String := s!"{x} ({hex (bits32 x).toNat})"
def show64 (x : Float) : String := s!"{x} ({hex (bits64 x).toNat})"

/-- The specification's values against the compiled code's, compared by `key`: `holds`, or the first entries
that differ. -/
def compareBy {α κ : Type} [BEq κ] (key : α → κ) (fmt : α → String) (spec compiled : Array α) (what : String := "") :
    Outcome :=
  let bad := (List.range (max spec.size compiled.size)).filter fun i => spec[i]?.map key != compiled[i]?.map key
  if bad.isEmpty then .holds (if what.isEmpty then s!"{spec.size} values" else what)
  else
    let shown := (bad.take 4).map fun i =>
      s!"[{i}] specification {(spec[i]?.map fmt).getD "none"}, compiled {(compiled[i]?.map fmt).getD "none"}"
    .refuted s!"{bad.length} of {max spec.size compiled.size} values differ{if what.isEmpty then "" else s!" ({what})"}: {"; ".intercalate shown}"

/-- Bit for bit, `Float32`. -/
def compare32 (spec compiled : Array Float32) (what : String := "") : Outcome := compareBy bits32 show32 spec compiled what
/-- Bit for bit, `Float`. -/
def compare64 (spec compiled : Array Float) (what : String := "") : Outcome := compareBy bits64 show64 spec compiled what

/-- **A test that runs when the package is built**: an input the library must reject (`fail_if_success`,
`#guard_msgs` next to the test). The module builds only if the input is rejected, so the test holds wherever the
package was built. -/
def rejectedAtBuild (what : String) : Unit → IO Outcome :=
  fun _ => pure (.holds s!"rejected when the package is built: {what}")

/-- The first refutation of a list of outcomes, else the first error, crash or timeout, else `holds` with the count, or `skipped` when
every case is. -/
def Outcome.all (os : List (String × Outcome)) : Outcome := Id.run do
  match os.find? fun o => o.2 matches .refuted _ with
  | some (n, .refuted w) => .refuted s!"{n}: {w}"
  | _ =>
    match os.find? fun o => o.2 matches .error _ | .crashed _ | .timeout _ with
    | some (n, .crashed h) => .crashed s!"{n}: {h}"
    | some (n, o) => .error s!"{n}: {o.detail}"
    | none =>
      let skipped := os.filter (·.2 matches .skipped _)
      if let (n, o) :: _ := skipped then
        if skipped.length == os.length then return .skipped s!"{n}: {o.detail}"
      -- a launch that did not run C although the logic allows it is said, also through a list of cases
      let saying (w : String) := (os.filter fun o => (o.2.detail.splitOn w).length > 1).length
      let count (w what : String) := if saying w == 0 then "" else s!", {saying w} with {what}"
      .holds s!"{os.length} cases{if skipped.isEmpty then "" else s!", {skipped.length} skipped"}{count "no JIT" "no JIT"}{count "the C refuses" "a launch where the C refuses what the logic allows"}\
        {count "(no text" "a kernel that has no text"}"

/-- The variable by which the runner tells a test what `programUpToDate name` said. -/
def askedVar (name : String) : String := s!"NATIVEFALSE_UP_TO_DATE_{name}"

/-- **Whether a program of this package is what its sources say now** (`lake build --no-build`), or `none` when Lake cannot be asked. An
old program answers as a new one does. Lake's answer also depends on `LAKE_ARTIFACT_CACHE` (the paths of the objects that were linked), so a
program is old when it is old with the variable as it is, set and unset. -/
def programUpToDate (name : String) : IO (Option Bool) := do
  -- the runner asks once for all its tests, and tells them
  match ← IO.getEnv (askedVar name) with
  | some "true" => return some true
  | some "false" => return some false
  | some "unknown" => return none
  | _ => pure ()
  -- `<package>/.lake/build/bin/<program>`
  let some root := ((← IO.appPath).parent >>= (·.parent) >>= (·.parent) >>= (·.parent)) | return none
  for v in [none, some "true", some "false"] do
    try
      let out ← IO.Process.output { cmd := "lake", args := #["build", "--no-build", name], cwd := root,
                                    env := (v.map fun v => ("LAKE_ARTIFACT_CACHE", some v)).toArray }
      if out.exitCode == 0 then return some true
      -- 3: "target is out-of-date and needs to be rebuilt"; anything else is no answer
      if out.exitCode != 3 then return none
    catch _ => return none
  return some false

end NumLeanNativeFalse
