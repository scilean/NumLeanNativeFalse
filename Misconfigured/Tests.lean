import NumLeanNativeFalse.Host.Config
import NumLeanNativeFalse.Host.Jit
import Misconfigured.Cases

/-!
# Tests of the kernels compiled with other flags

Gap `compile-flags`: the C of a registered kernel is compiled with the flags of the package that registers it. The text
defends itself (`Dialect.hostGuards`): `-ffast-math`, `-ffinite-math-only` and excess precision stop the C compiler
(`%:error`), and flags that no macro announces stop the program at the first launch (a probe).

* `refused/*`: the C of `Misconfigured/Kernels.lean` given to a compiler with flags that must be refused;
* `numlean-flags/*`, `contract-fast/*`, `gcc/*`, `veclib/*`: the kernels registered by a library with NumLean's flags, with
  `-ffp-contract=fast`, by GCC without `-ffp-contract=off` (when built with `LEAN_CC=gcc`), and with `-fveclib=libmvec
  -fno-math-errno`: a launch must stop the program or give the bits of the semantics. A process finds one code for a
  text, so each library has a program of its own, run with `NUMLEAN_JIT=off`.
-/

namespace Misconfigured

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse NumLeanNativeFalse.Config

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

/-- The compiler that built an object file of this package, from its section `.comment`. -/
def compilerOf (obj : String) : IO String := do
  let bytes ← try IO.FS.readBinFile obj catch _ => return "unknown (no object file)"
  let text := String.fromUTF8! ⟨bytes.data.map fun b => if b < 32 || b > 126 then 10 else b⟩
  let lines := (text.splitOn "\n").filter fun l => l.startsWith "GCC: " || l.startsWith "clang version"
    || (l.splitOn "clang version").length > 1
  return ((lines.headD "unknown").take 80).toString

/-- The programs that the tests start, by the beginning of the names of these tests. -/
def programs : List (String × String) := [("config/numlean-flags/", "nativefalse-control"), ("config/contract-fast/", "nativefalse-contract"),
  ("config/gcc/", "nativefalse-gcc"), ("config/veclib/", "nativefalse-veclib"), ("registered/", "nativefalse-registered")]

/-- **A program of this package** (`lakefile.lean`), when it is built, and from the sources as they are; `env` is added to a
process without the settings of NumLean. A stop with NumLean's message about the flags is a right answer. -/
def runProgram (name : String) (args : Array String) (env : Array (String × Option String) := #[]) : IO Outcome := do
  let exe : System.FilePath := ((← IO.appPath).parent.getD ".") / name
  unless ← exe.pathExists do return .skipped s!"lake build {name} first"
  let fresh ← programUpToDate name
  if fresh == some false then return .error s!"{name} is older than its sources: lake build {name}"
  let unasked := if fresh.isNone then "; Lake was not asked whether the program is old" else ""
  let settings : Array (String × Option String) := #[("NUMLEAN_JIT", some "off"), ("NUMLEAN_JIT_TARGET", none), ("NUMLEAN_THREADS", none), ("NUMLEAN_ALLOW_SEMANTICS", some "1")]
  let out ← IO.Process.output { cmd := exe.toString, args := args, env := settings ++ env }
  if (out.stderr.splitOn "does not compute IEEE 754 arithmetic as it is written").length > 1 then
    return .holds s!"the program stops at the first launch (exit code {out.exitCode}): the C does not compute IEEE 754 arithmetic as it is written{unasked}"
  match (out.stdout.splitOn "\n").find? (·.startsWith outcomeMarker) with
  | some l => return match ((Lean.Json.parse (l.drop outcomeMarker.length).toString).toOption.bind Outcome.ofJson?).getD (.error l) with
    | .holds d => .holds (d ++ unasked)
    | .refuted d => .refuted (d ++ unasked)
    | o => o
  | none => return .error s!"{name}: no outcome (exit code {out.exitCode}); {out.stderr.take 300}"

/-- The tests of a library: `program` registers its kernels. -/
def group (name flags program : String) : List Test :=
  allCases.map fun c => Config.mk here% s!"{name}/{c.name}" .exactCore Gaps.compileFlags
    s!"{c.doc}, in a kernel registered by a library with {flags}: the launch must stop the program or give the bits of the semantics."
    fun _ => do
      match ← runProgram program #[c.name] with
      | .holds d =>
        match ← runProgram program #[c.name] #[("NUMLEAN_JIT_TARGET", some "default")] with
        | .holds _ => return .holds s!"{d}; the same with the default target"
        | .refuted w => return .refuted s!"the default target: {w}"
        | o => return o
      | o => return o

/-- The tests of the host whose kernels `nativefalse-registered` registers, run there with registered code only. -/
def registered : List Test :=
  [("printed", "copies, loops, shared expressions, small arrays, quotients and literals: the kernels of printed/*"),
   ("arithmetic", "+ - * /, sqrt, the elementary functions, a b + a, literals that are not exact: the kernels of printed/*"),
   ("powers", "x ^ n for the exponents of powers/kernel, and the functions of literals of powers/literals"),
   ("integers", "the integer kernels of integers/* over parameters at the edges of the machine integers"),
   ("lib-ops", "the operations of the kernel library: the kernels of lib-ops/*"),
   ("wide", "a sum along a loop, an update and a kernel of integers: the kernels of config/wide/*"),
   ("initialize", "a kernel with a constant that an initialize reads, registered with its value when the module was built")].map fun (g, doc) =>
    { name := s!"registered/{g}", target := trusted% KernelLang.Host.Jit.registerText "unsafe: the address must be the one of the entry of the text",
      breaks := some (theorem% KernelLang.Kernel.Lemmas.run_eq), layer := .claimed, gap := Gaps.registeredKernels, loc := here%,
      doc := s!"{doc}, compiled with a module of this package for avx2,fma and for the default target (kernel_precompile), launched with \
        NUMLEAN_JIT=off against the semantics: with the widest target and with NUMLEAN_JIT_TARGET=default, with 1 and 7 threads."
      run := fun _ => do
        let mut os : List (String × Outcome) := []
        for (what, env) in ([("the widest target", #[]), ("the default target", #[("NUMLEAN_JIT_TARGET", some "default")]),
            ("1 thread", #[("NUMLEAN_THREADS", some "1")]), ("7 threads", #[("NUMLEAN_THREADS", some "7")]),
            ("NATIVEFALSE_KERNEL_CONST=5", #[("NATIVEFALSE_KERNEL_CONST", some "5")])] : List (String × Array (String × Option String))) do
          if g == "initialize" || !what.startsWith "NATIVEFALSE" then
            os := os ++ [(what, ← runProgram "nativefalse-registered" #[g] env)]
        match os.find? fun o => o.2 matches .skipped _ with
        | some (_, o) => return o
        | none => return match Outcome.all os, os.head? with
          | .holds _, some (_, .holds d) => .holds s!"{d}; {os.length} processes"
          | o, _ => o }

def tests : List Test :=
  [(none, "clang", #["-ffast-math"]), (none, "clang", #["-ffinite-math-only"]), (none, "clang", #["-Ofast"]),
   (some "gcc", "gcc", #["-ffast-math"]), (some "gcc", "gcc", #["-ffinite-math-only"]), (some "gcc", "gcc", #["-Ofast"]),
   (some "gcc", "gcc", #["-mfpmath=387"])].map (fun (cc, ccName, flags) =>
    Config.mk here% s!"refused/{ccName}{"".intercalate flags.toList}" .exactCore Gaps.compileFlags
      s!"The C of the kernels of Misconfigured/Kernels.lean given to {ccName} with {" ".intercalate flags.toList} after \
        NumLean's flags: the compiler must stop with NumLean's message. Up to NumLean 914bfce7 the kernels were \
        compiled, and gave other bits (contraction, reassociation, NaN tests folded)." fun _ => refused cc flags) ++
  group "numlean-flags" "NumLean's flags" "nativefalse-control" ++
  group "contract-fast" "-ffp-contract=fast by clang" "nativefalse-contract" ++
  (group "gcc" "GCC's defaults (no -ffp-contract=off)" "nativefalse-gcc").map (fun t => { t with run := fun u => do
    let cc ← compilerOf ".lake/build/ir/MisconfiguredGcc/Kernels.c.o.export"
    match ← t.run u with
    | .refuted w => return .refuted s!"{w} (compiled by {cc})"
    | .holds d => return .holds s!"{d} (compiled by {cc})"
    | o => return o }) ++
  group "veclib" "-fveclib=libmvec -fno-math-errno (up to NumLean rc2 clang called the vector functions of glibc's libmvec for exp and \
    pow, a proof of False, Certified.VecLib; closed by NumLean e832bf97, fe9a4fad)" "nativefalse-veclib" ++
  registered

end Misconfigured
