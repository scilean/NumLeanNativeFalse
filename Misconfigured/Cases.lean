import NumLeanNativeFalse.Host.Printed
import MisconfiguredTemplate

/-!
# The programs of the `compile-flags` tests

A module registers the code of the kernels of `MisconfiguredTemplate` with the flags of its library; `program` is the `main` of a
program that imports it: it launches one kernel against the semantics, with the registered code and no other, and prints the outcome
as the runner's children do.
-/

namespace Misconfigured

open NumLean NumLean.KernelLang NumLeanNativeFalse NumLeanNativeFalse.Printed

/-- A kernel of two buffers of reals, for a list of tests. -/
structure Case where
  name : String
  doc : String
  k : ElemKernel .real
  h : k.sig.bufs = [.real, .real]
  hp : k.sig.params = []

def allCases : List Case := [
  ⟨"contraction", "x * y + x, which the C compiler may fuse", Template.mulAdd, rfl, rfl⟩,
  ⟨"reassociation", "(x + y) - y, which reassociation folds to x", Template.addSub, rfl, rfl⟩,
  ⟨"nan-test", "select(x != x, 1, 0) on NaNs", Template.isNaN, rfl, rfl⟩,
  ⟨"signed-zero", "x + 0.0 at x = -0", Template.addZero, rfl, rfl⟩,
  ⟨"max-nan", "max(x, y) on NaNs (the text tests b != b)", Template.maxK, rfl, rfl⟩,
  ⟨"inf-minus-inf", "x * 1e300 - x * 1e300 (inf - inf is a NaN)", Template.infSub, rfl, rfl⟩,
  ⟨"exp", "exp x, which a library of vector functions may compute", Template.expK, rfl, rfl⟩,
  ⟨"pow", "x ^ 7, a call of pow", Template.powK, rfl, rfl⟩]

/-- The launches of a case at both scalars. -/
def Case.run (c : Case) : Outcome :=
  let n := 4096
  cases [("Float32", binary p32 c.k c.h c.hp (floats32 n 1) (floats32 n 2)),
    ("Float64", binary p64 c.k c.h c.hp (floats64 n 1) (floats64 n 2))]

/-- `holds` only when the launches ran registered code: with `NUMLEAN_JIT=off` nothing is compiled or loaded, and a kernel that is
not registered runs the semantics. -/
def registeredOnly (o : Outcome) : IO Outcome := do
  let c ← Host.Jit.count 0
  let l ← Host.Jit.count 1
  return match o with
    | .holds d =>
      if c + l != 0 then .error s!"the JIT compiled {c} kernels and loaded {l}: run with NUMLEAN_JIT=off"
      else if (d.splitOn "no JIT").length > 1 then .error s!"a kernel is not registered: {d}" else .holds s!"{d}, registered code"
    | o => o

/-- The `main` of a program: the case named by the first argument. -/
def program (args : List String) : IO UInt32 := do
  match allCases.find? fun c => some c.name == args.head? with
  | none => IO.eprintln "the name of a case, please"; return 2
  | some c =>
    let o ← try registeredOnly c.run catch e => pure (Outcome.error (toString e))
    IO.println (outcomeMarker ++ o.toJson.compress)
    return 0

end Misconfigured
