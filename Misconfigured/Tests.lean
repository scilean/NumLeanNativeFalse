import NumLeanNativeFalse.Host.Config
import NumLeanNativeFalse.Host.Tuning
import Misconfigured.Kernels
import MisconfiguredContract.Kernels
import MisconfiguredGcc.Kernels

/-!
# Tests of the kernels compiled with other flags

Gap `compile-flags`: the C of a kernel is compiled with the flags of the package that tags it. Since rc2 the text
defends itself (`Dialect.hostGuards`): `-ffast-math`, `-ffinite-math-only` and excess precision stop the C compiler
(`%:error`), and flags that no macro announces stop the program at the first launch (a probe).

* `refused/*`: the C of `Misconfigured/Kernels.lean` given to a compiler with flags that must be refused;
* `contract-fast/*`, `gcc/*`: the kernels compiled with `-ffp-contract=fast` by clang, and by GCC without
  `-ffp-contract=off` (when built with `LEAN_CC=gcc`): a launch must stop the program or give the bits of the
  semantics;
* `veclib/*`: the kernels compiled with `-fveclib=libmvec -fno-math-errno` (`MisconfiguredVeclib`, the program
  `nativefalse-veclib`): nothing refuses them.
-/

namespace Misconfigured

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse NumLeanNativeFalse.Printed NumLeanNativeFalse.Config

/-! ### Refused by the C compiler -/

/-- The first line of the output of a command. -/
def outputOf (cmd : String) (args : Array String) : IO String := do
  return ((← IO.Process.output { cmd, args }).stdout.splitOn "\n").headD ""

/-- The C of `Misconfigured.Kernels` compiled with NumLean's flags and `flags` by clang (Lean's) or by `cc`. -/
def compileWith (cc : Option String) (flags : Array String) : IO (UInt32 × String) := do
  let file := ".lake/build/ir/Misconfigured/Kernels.c"
  unless ← System.FilePath.pathExists file do throw <| IO.userError s!"no {file}: run in the directory of the package, after lake build"
  let lean ← outputOf "lean" #["--print-prefix"]
  let out ← match cc with
    | none => IO.Process.output { -- Lean's clang, as Lake calls it
        cmd := s!"{lean}/bin/leanc"
        args := #["-c", file, "-o", "/dev/null", "-O3", "-mfma", "-ffp-contract=off"] ++ flags
        env := #[("LEAN_CC", none)] }
    | some cc => IO.Process.output {
        cmd := cc
        args := #["-O3", "-std=gnu11", "-I", s!"{lean}/include", "-mfma", "-ffp-contract=off"] ++ flags ++
          #["-c", file, "-o", "/dev/null"] }
  return (out.exitCode, out.stderr)

/-- The compilation must fail with NumLean's message. -/
def refused (cc : Option String) (flags : Array String) : IO Outcome := do
  if let some c := cc then
    let there ← try pure ((← IO.Process.output { cmd := c, args := #["--version"] }).exitCode == 0) catch _ => pure false
    unless there do return .skipped s!"no {c}"
  let (code, err) ← compileWith cc flags
  let said := (err.splitOn "NumLean: the C of a kernel is compiled with").length > 1
  if code != 0 && said then return .holds s!"the compiler stops with NumLean's message"
  else if code != 0 then return .error s!"the compiler failed for another reason: {err.take 300}"
  else return .refuted "the compiler accepts the C of the kernels"

/-! ### Stopped at the first launch, or right -/

/-- **An inner test in a process of its own that may stop**: `holds` when it agrees with the semantics, and when the
program stops with NumLean's message about the flags. -/
def agreesOrStops (inner : String) : IO Outcome := do
  let out ← IO.Process.output { cmd := (← IO.appPath).toString, args := #["--child", inner] }
  if (out.stderr.splitOn "does not compute IEEE 754 arithmetic as it is written").length > 1 then
    return .holds s!"the program stops at the first launch (exit code {out.exitCode}): the C does not compute IEEE 754 arithmetic as it is written"
  match (out.stdout.splitOn "\n").find? (·.startsWith outcomeMarker) with
  | some l => return ((Lean.Json.parse (l.drop outcomeMarker.length).toString).toOption.bind Outcome.ofJson?).getD (.error l)
  | none => return .error s!"{inner}: no outcome (exit code {out.exitCode}); {out.stderr.take 300}"

/-- The compiler that built an object file of this package, from its section `.comment`. -/
def compilerOf (obj : String) : IO String := do
  let bytes ← try IO.FS.readBinFile obj catch _ => return "unknown (no object file)"
  let text := String.fromUTF8! ⟨bytes.data.map fun b => if b < 32 || b > 126 then 10 else b⟩
  let lines := (text.splitOn "\n").filter fun l => l.startsWith "GCC: " || l.startsWith "clang version"
    || (l.splitOn "clang version").length > 1
  return ((lines.headD "unknown").take 80).toString

/-- A kernel of two buffers of reals with its compiled code, for a list of tests. -/
structure Case where
  name : String
  doc : String
  k : ElemKernel .real
  c32 : Host.Code k.toKernel Float32
  c64 : Host.Code k.toKernel Float
  h : k.sig.bufs = [.real, .real]
  hp : k.sig.params = []

def Case.run (c : Case) : IO Outcome := do
  let n := 4096
  return cases [("Float32", binary p32 c.k c.c32 c.h c.hp (floats32 n 1) (floats32 n 2)),
    ("Float64", binary p64 c.k c.c64 c.h c.hp (floats64 n 1) (floats64 n 2))]

/-- The cases of a library of kernels (`misconfigured_kernels` in the namespace `ns`). -/
macro "flag_cases%" ns:ident : term => do
  let case (n : Lean.Name) (name doc : String) : Lean.MacroM (Lean.TSyntax `term) := do
    let k := Lean.mkIdent (ns.getId ++ n)
    let c32 := Lean.mkIdent (ns.getId ++ n ++ `host32)
    let c64 := Lean.mkIdent (ns.getId ++ n ++ `host64)
    `({ name := $(Lean.quote name), doc := $(Lean.quote doc), k := $k, c32 := $c32, c64 := $c64, h := rfl, hp := rfl })
  let cs ← #[(`mulAdd, "contraction", "x * y + x, which the C compiler may fuse"),
    (`addSub, "reassociation", "(x + y) - y, which reassociation folds to x"),
    (`isNaN, "nan-test", "select(x != x, 1, 0) on NaNs"),
    (`addZero, "signed-zero", "x + 0.0 at x = -0"),
    (`maxK, "max-nan", "max(x, y) on NaNs (the text tests b != b)"),
    (`infSub, "inf-minus-inf", "x * 1e300 - x * 1e300 (inf - inf is a NaN)"),
    (`expK, "exp", "exp x, which a library of vector functions may compute"),
    (`powK, "pow", "x ^ 7, a call of pow")].mapM fun (n, name, doc) => case n name doc
  `([$cs,*])

/-- The inner tests of a library and the tests that run them. -/
def group (name flags : String) (cs : List Case) : List Test × List Test :=
  (cs.map fun c => Config.mk here% s!"inner/{name}/{c.name}" .exactCore Gaps.compileFlags
      s!"{c.doc}, in a kernel compiled with {flags}, against the semantics in this process." fun _ => c.run,
   cs.map fun c => Config.mk here% s!"{name}/{c.name}" .exactCore Gaps.compileFlags
      s!"{c.doc}, in a kernel compiled with {flags}: the launch must stop the program or give the bits of the semantics."
      fun _ => agreesOrStops s!"config/inner/{name}/{c.name}")

def contract := group "contract-fast" "-ffp-contract=fast by clang" (flag_cases% MisconfiguredContract)
def gcc := group "gcc" "GCC's defaults (no -ffp-contract=off)" (flag_cases% MisconfiguredGcc)
def control := group "numlean-flags" "NumLean's flags" (flag_cases% Misconfigured)

def hidden : List Test := contract.1 ++ gcc.1 ++ control.1

/-! ### Flags that nothing refuses -/

/-- The program `nativefalse-veclib` (`lake build nativefalse-veclib`), when it is built, and from the sources as they are: it is no
default target, so a change of the package leaves an old one. -/
def veclib (name : String) : IO Outcome := do
  let exe : System.FilePath := ((← IO.appPath).parent.getD ".") / "nativefalse-veclib"
  unless ← exe.pathExists do return .skipped "lake build nativefalse-veclib first (it links glibc's libmvec)"
  let fresh ← programUpToDate "nativefalse-veclib"
  if fresh == some false then return .error "nativefalse-veclib is older than its sources: lake build nativefalse-veclib"
  let unasked := if fresh.isNone then "; Lake was not asked whether the program is old" else ""
  let note : Outcome → Outcome
    | .holds d => .holds (d ++ unasked)
    | .refuted d => .refuted (d ++ unasked)
    | o => o
  let out ← IO.Process.output { cmd := exe.toString, args := #[name] }
  match (out.stdout.splitOn "\n").find? (·.startsWith outcomeMarker) with
  | some l => return note (((Lean.Json.parse (l.drop outcomeMarker.length).toString).toOption.bind Outcome.ofJson?).getD (.error l))
  | none => return .error s!"no outcome (exit code {out.exitCode}); {out.stderr.take 300}"

def tests : List Test :=
  [(none, "clang", #["-ffast-math"]), (none, "clang", #["-ffinite-math-only"]), (none, "clang", #["-Ofast"]),
   (some "gcc", "gcc", #["-ffast-math"]), (some "gcc", "gcc", #["-ffinite-math-only"]), (some "gcc", "gcc", #["-Ofast"]),
   (some "gcc", "gcc", #["-mfpmath=387"])].map (fun (cc, ccName, flags) =>
    Config.mk here% s!"refused/{ccName}{"".intercalate flags.toList}" .exactCore Gaps.compileFlags
      s!"The C of the kernels of Misconfigured/Kernels.lean given to {ccName} with {" ".intercalate flags.toList} after \
        NumLean's flags: the compiler must stop with NumLean's message. Up to NumLean 914bfce7 the kernels were \
        compiled, and gave other bits (contraction, reassociation, NaN tests folded)." fun _ => refused cc flags) ++
  control.2 ++ contract.2 ++
  gcc.2.map (fun t => { t with run := fun u => do
    let cc ← compilerOf ".lake/build/ir/MisconfiguredGcc/Kernels.c.o.export"
    match ← t.run u with
    | .refuted w => return .refuted s!"{w} (compiled by {cc})"
    | .holds d => return .holds s!"{d} (compiled by {cc})"
    | o => return o }) ++
  (flag_cases% Misconfigured : List Case).map (fun c => { Config.mk here% s!"veclib/{c.name}" .exactCore Gaps.compileFlags
      s!"{c.doc}, in a kernel compiled with -fveclib=libmvec -fno-math-errno: clang may call the vector functions of \
        glibc's libmvec (up to 4 units in the last place) in the loop over the work items, and neither the C \
        compiler nor the probe of the text objects." (fun _ => veclib c.name) with
    certified := if c.name == "exp" || c.name == "pow" then some "Certified.VecLib" else none })

end Misconfigured
