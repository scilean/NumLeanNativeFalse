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

* its **target**: the declaration whose run-time body it runs (`target% f` checks, when this library is compiled,
  that `f` exists and carries `@[implemented_by]` or `@[extern]`);
* the theorem it **breaks** when it finds a difference (`theorem% t` checks that `t` is a theorem);
* its **layer**: how much of the device the claim under test needs (`Layer`).
-/

namespace NumLeanFalse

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

/-- One test. -/
structure Test where
  /-- `group/name`, unique. -/
  name : String
  /-- The declaration whose run-time body the test runs. -/
  target : Name
  /-- The theorem that a difference refutes; `none` for a test of something else (that an analysis ends). -/
  breaks : Option Name
  layer : Layer
  /-- One sentence: what is run and what it is compared with. -/
  doc : String
  /-- A hypothesis of the launch that the test assumes without a proof (a refutation is then not yet a proof of
  `False`). -/
  assumes : Option String := none
  run : IO Outcome

/-- `target% f`: the name `f`, checked to be a declaration with `@[implemented_by]` or `@[extern]`. -/
elab "target% " id:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let env ← getEnv
  unless (Compiler.getImplementedBy? env n).isSome || isExtern env n do
    throwErrorAt id "{n} has neither @[implemented_by] nor @[extern]: it is not trusted run-time code"
  return toExpr n

/-- `theorem% t`: the name `t`, checked to be a theorem (or a law: a field of a class of propositions). -/
elab "theorem% " id:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let info ← getConstInfo n
  unless ← Meta.isProp info.type do
    throwErrorAt id "{n} is not a theorem"
  return toExpr n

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

end NumLeanFalse
