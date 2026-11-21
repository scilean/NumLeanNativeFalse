import Lean
import NumLeanKernel
import NumLeanKernelOpenCL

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
* its **layer**: how much of the device the claim under test needs (`Layer`).
-/

namespace NumLeanNativeFalse

open Lean Elab Term Meta

/-- What a test's claim asks of the hardware. A refutation in a low layer is a defect of the software; in a high
layer it may be a property of the device. -/
inductive Layer where
  /-- No floating-point arithmetic: reals are moved, integers computed, launches set up. Holds on every device,
  or it is a bug. -/
  | plumbing
  /-- `+ - *`, comparisons, conversions of small integers, negation, `abs`, `min`, `max`: correctly rounded by
  IEEE 754 and required so by OpenCL. -/
  | exactCore
  /-- `/` and `sqrt`: correctly rounded only on a device that says so. -/
  | claimed
  /-- Only NumLean's rounding laws (an error bound), not the bits. -/
  | lawful
  /-- `exp`, `log`, `sin`, `cos`: no standard fixes the result. -/
  | unspecified
  deriving DecidableEq, Repr, Inhabited

def Layer.num : Layer → Nat
  | .plumbing => 0 | .exactCore => 1 | .claimed => 2 | .lawful => 3 | .unspecified => 4

def Layer.name : Layer → String
  | .plumbing => "plumbing" | .exactCore => "exact core" | .claimed => "claimed by the device"
  | .lawful => "lawful rounding" | .unspecified => "unspecified"

/-- What a test found. -/
inductive Outcome where
  /-- The run-time body returned what the logical body says, on every input tried. -/
  | holds (detail : String := "")
  /-- A difference: the witness says where. The theorem named by the test is false of what runs. -/
  | refuted (witness : String)
  /-- The test does not apply to this device. -/
  | skipped (why : String)
  /-- The test itself failed. -/
  | error (msg : String)
  /-- No answer in the time allowed (set by the runner). -/
  | timeout (seconds : Nat)
  /-- The process of the test died (set by the runner). -/
  | crashed (how : String)
  deriving Repr, Inhabited

def Outcome.tag : Outcome → String
  | .holds _ => "holds" | .refuted _ => "REFUTED" | .skipped _ => "skipped" | .error _ => "error"
  | .timeout _ => "TIMEOUT" | .crashed _ => "CRASHED"

def Outcome.detail : Outcome → String
  | .holds d => d | .refuted w => w | .skipped w => w | .error m => m
  | .timeout s => s!"no answer in {s} s" | .crashed h => h

def Outcome.toJson (o : Outcome) : Json :=
  Json.mkObj [("outcome", o.tag.toLower), ("detail", o.detail)]

def Outcome.ofJson? (j : Json) : Option Outcome := do
  let t ← (j.getObjValAs? String "outcome").toOption
  let d := ((j.getObjValAs? String "detail").toOption).getD ""
  match t with
  | "holds" => some (.holds d) | "refuted" => some (.refuted d) | "skipped" => some (.skipped d)
  | "error" => some (.error d) | _ => none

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
the printed kernel computes the semantics involves a printer (safe Lean whose output a device runs), the launch
that runs it and the theorem that says the two agree; that a refused launch has no value involves an `@[extern]`
function and every launch built on it. The declarations are listed so that a report can link to them, each with
how it is trusted (`target%`, `trusted%`). -/
structure Gap where
  /-- A short name, unique: the key of the gap in a report. -/
  id : String
  /-- What is believed, as a statement. -/
  claim : String
  /-- The kind of gap: `attached code`, `printed code`, `believed data`, `error handling`, `model of the device`,
  `analysis`. -/
  kind : String
  /-- Why it is only believed, in a sentence or two. -/
  doc : String
  /-- The declarations involved. -/
  decls : List Target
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
  run : IO Outcome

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
code (`kernel_extern`), a printer whose output a device runs, a string that a backend prints (`FnSpec.prim`), a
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
  for (n, info) in env.constants.map₁.toList do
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

/-! ### Observations

A real is observed by its bits. **All NaNs are one value**: IEEE 754 does not fix the payload or the sign of a
NaN that an operation produces. -/

def bits32 (x : Float32) : UInt32 := if x.isNaN then 0x7fc00000 else x.toBits

def show32 (x : Float32) : String := s!"{x} (0x{String.ofList (Nat.toDigits 16 (bits32 x).toNat)})"

/-- The model's values against the device's: `holds`, or the first entries that differ. -/
def compare32 (model device : Array Float32) (what : String := "") : Outcome :=
  let bad := (List.range (max model.size device.size)).filter fun i =>
    (model[i]?.map bits32) != (device[i]?.map bits32)
  if bad.isEmpty then .holds (if what.isEmpty then s!"{model.size} values" else what)
  else
    let shown := (bad.take 4).map fun i =>
      s!"[{i}] model {(model[i]?.map show32).getD "none"}, device {(device[i]?.map show32).getD "none"}"
    .refuted s!"{bad.length} of {max model.size device.size} values differ{if what.isEmpty then "" else s!" ({what})"}: {"; ".intercalate shown}"

/-- The first refutation of a list of outcomes, else the first error, else `holds` with the count. -/
def Outcome.all (os : List (String × Outcome)) : Outcome :=
  match os.find? fun o => o.2 matches .refuted _ with
  | some (n, .refuted w) => .refuted s!"{n}: {w}"
  | _ =>
    match os.find? fun o => o.2 matches .error _ with
    | some (n, o) => .error s!"{n}: {o.detail}"
    | none => .holds s!"{os.length} cases"

end NumLeanNativeFalse
