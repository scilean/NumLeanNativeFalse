import NumLeanNativeFalse.Host.Powers
import NumLeanNativeFalse.Host.Tuning
import NumLeanNativeFalse.Host.LibOps
import MisconfiguredTemplate

/-!
# The kernels compiled when the program runs

The JIT (`Host.Jit`) prints a kernel, compiles it with a C compiler that it finds, keeps the library in a directory of the
user and runs it: logically every launch is the semantics. Every launch of the other host tests already runs the JIT's
code (`jitRun`). Here is what is around it:

* `jit/settings`: the same launches (`battery`) in processes with an empty cache, a full one, one whose libraries were
  destroyed or exchanged, with the portable target, without a compiler, with 1 and 7 threads;
* `jit/flags/*`: compilers that add a flag that changes floating-point arithmetic: the text must refuse it
  (`Dialect.hostGuards`), stop the program, or still give the right bits. It is the text of the precompiled kernels too;
* `jit/cache/environment`: the key of the disk cache names the compiler (path, size, time) and not its environment;
* `jit/cache/private-directory`: `dirPrivate` on relative paths and symbolic links;
* `jit/constants/*`: constants of the logic whose value is a setting of the process (`kernelServed`, `theTarget`,
  `Par.cap`): two processes give one constant two values;
* `jit/concurrent`: first launches of many kernels from many tasks.
-/

namespace NumLeanNativeFalse.JitTests

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse.Printed NumLeanNativeFalse.Powers

/-! ### A list of launches -/

namespace Flags

-- `(x + y) - y`, `x != x`, `x + 0.0`, a sum along a loop, `max`, `inf - inf`: the expressions that flags change
misconfigured_kernels

/-- Divisions by literals: with "reciprocal math" a product with the rounded inverse. -/
@[kernel_extern] def divLit : ElemKernel .real := kernel% [x, y] => return x[gid] / 3.0 + y[gid] / 10.0

end Flags

/-- The sum along a loop of `n` products at 4 work items. -/
def sumCase {R Rs : Type} {Rt : {r : Rank} → Shape r → Type} [ROps R] [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R]
    [TensorKernelOps Rs R] {n : Nat} (X : Prec R) (c : Host.Code Flags.sumLoop.toKernel R) (x y : Tensor R (Fin n)) : Outcome :=
  launch X c ((Int.ofNat n, ()) : Env R [.int]) ((AnyBuf.ofTensor x, AnyBuf.ofTensor y, ()) : Ins R [.real, .real]) [4] (vec 4 fun _ => X.ofFloat 0)

/-- Launches whose bits a wrong flag, a wrong library or a wrong function changes, by the JIT against the semantics. -/
def batteryCases (_ : Unit) : List (String × Outcome) := Id.run do
  let n := 1024
  let x := floats32 n 1
  let y := floats32 n 2
  let u := floats64 n 1
  let v := floats64 n 2
  let mut os : List (String × Outcome) := [
    ("a b + a, Float32", binary p32 mulAddK mulAddK.host32 rfl rfl x y), ("a b + a, Float64", binary p64 mulAddK mulAddK.host64 rfl rfl u v),
    ("exact, Float32", binary p32 exactK exactK.host32 rfl rfl x y), ("exact, Float64", binary p64 exactK exactK.host64 rfl rfl u v),
    ("literals, Float32", binary p32 litK litK.host32 rfl rfl x y), ("literals, Float64", binary p64 litK litK.host64 rfl rfl u v),
    ("a / b, Float32", binary p32 divK divK.host32 rfl rfl x y), ("a / b, Float64", binary p64 divK divK.host64 rfl rfl u v),
    ("sqrt, Float32", binary p32 sqrtK sqrtK.host32 rfl rfl x y), ("sqrt, Float64", binary p64 sqrtK sqrtK.host64 rfl rfl u v),
    ("sin + cos, Float32", binary p32 sinCosK sinCosK.host32 rfl rfl x y), ("sin + cos, Float64", binary p64 sinCosK sinCosK.host64 rfl rfl u v),
    ("exp, Float32", binary p32 expK expK.host32 rfl rfl x y), ("exp, Float64", binary p64 expK expK.host64 rfl rfl u v),
    ("(a + b) - b, Float32", binary p32 Flags.addSub Flags.addSub.host32 rfl rfl x y), ("(a + b) - b, Float64", binary p64 Flags.addSub Flags.addSub.host64 rfl rfl u v),
    ("a != a, Float32", binary p32 Flags.isNaN Flags.isNaN.host32 rfl rfl x y), ("a != a, Float64", binary p64 Flags.isNaN Flags.isNaN.host64 rfl rfl u v),
    ("a + 0, Float32", binary p32 Flags.addZero Flags.addZero.host32 rfl rfl x y), ("a + 0, Float64", binary p64 Flags.addZero Flags.addZero.host64 rfl rfl u v),
    ("max, Float32", binary p32 Flags.maxK Flags.maxK.host32 rfl rfl x y), ("max, Float64", binary p64 Flags.maxK Flags.maxK.host64 rfl rfl u v),
    ("inf - inf, Float32", binary p32 Flags.infSub Flags.infSub.host32 rfl rfl x y), ("inf - inf, Float64", binary p64 Flags.infSub Flags.infSub.host64 rfl rfl u v),
    ("a / 3 + b / 10, Float32", binary p32 Flags.divLit Flags.divLit.host32 rfl rfl x y), ("a / 3 + b / 10, Float64", binary p64 Flags.divLit Flags.divLit.host64 rfl rfl u v),
    -- ordinary numbers: a sum of floats of every kind is a NaN
    ("a sum, Float32", sumCase p32 Flags.sumLoop.host32 (Tuning.vecOf (fun i => (Tuning.num i).toFloat32) n) (Tuning.vecOf (fun i => (Tuning.num (i + 7)).toFloat32) n)),
    ("a sum, Float64", sumCase p64 Flags.sumLoop.host64 (Tuning.vecOf Tuning.num n) (Tuning.vecOf (fun i => Tuning.num (i + 7)) n))]
  for r in [2, 3, 7] do
    if let (some c32, some c64) := (powF.host32 r, powF.host64 r) then
      os := os ++ [(s!"x ^ {r}, Float32", binary p32 (powF r) c32 rfl rfl (bases32 n) y),
        (s!"x ^ {r}, Float64", binary p64 (powF r) c64 rfl rfl (bases64 n) v)]
  return os

/-- The launches, and what the JIT did for them: kernels compiled, loaded from the disk, refused at the load. -/
def battery (_ : Unit) : IO Outcome := do
  let os ← hide (batteryCases ())
  match cases os with
  | .holds _ =>
    let c ← Host.Jit.count 0
    let l ← Host.Jit.count 1
    let r ← Host.Jit.count 2
    let served := (os.filter fun (_, o) => (o.detail.splitOn ", the JIT").length > 1).length
    return .holds s!"{os.length} launches, {served} by the JIT; compiled {c}, loaded {l}, refused {r}"
  | o => return o

/-! ### Processes with a setting -/

/-- A new empty directory that only the user can write. -/
def freshDir : IO System.FilePath := do
  let d ← IO.FS.createTempDir
  IO.setAccessRights d { user := { read := true, write := true, execution := true } }
  IO.FS.realPath d

/-- An inner test in a process with the environment `env` (over an environment without the settings of NumLean) and the
directory `cwd`: what it found, or `none` when the program stopped with NumLean's message about the flags. -/
def inner (name : String) (env : Array (String × Option String)) (cwd : Option System.FilePath := none) : IO (Option Outcome) := do
  let clear : Array (String × Option String) := #[("NUMLEAN_JIT", none), ("NUMLEAN_THREADS", none), ("NUMLEAN_CC", none),
    ("NUMLEAN_JIT_TARGET", none), ("NUMLEAN_ALLOW_SEMANTICS", some "1")]
  let out ← IO.Process.output { cmd := (← IO.appPath).toString, args := #["--child", name], env := clear ++ env, cwd }
  if (out.stderr.splitOn "does not compute IEEE 754 arithmetic as it is written").length > 1 then return none
  match (out.stdout.splitOn "\n").find? (·.startsWith outcomeMarker) with
  | some l => return some (((Lean.Json.parse (l.drop outcomeMarker.length).toString).toOption.bind Outcome.ofJson?).getD (.error l))
  | none => return some (.error s!"{name}: no outcome (exit code {out.exitCode}); {out.stderr.take 300}")

/-- The battery in a process; a program that stops is an error here. -/
def run (env : Array (String × Option String)) : IO Outcome := do
  return (← inner "jit/inner/battery" env).getD (.error "the program stopped: the arithmetic is not IEEE 754")

/-- The battery must hold and its counts must contain `want`. -/
def expect (want : String) (o : Outcome) : Outcome :=
  match o with
  | .holds d => if (d.splitOn want).length > 1 then .holds d else .refuted s!"expected \"{want}\", found \"{d}\""
  | o => o

/-- The libraries in a cache, sorted by name. -/
def libraries (cache : System.FilePath) : IO (Array System.FilePath) := do
  let dir := cache / "numlean" / "jit"
  return ((← dir.readDir).map (·.path)).filter (·.extension == some "so") |>.qsort (·.toString < ·.toString)

def settings (_ : Unit) : IO Outcome := do
  let cache ← freshDir
  try
    let env (more : Array (String × Option String)) := #[("XDG_CACHE_HOME", some cache.toString)] ++ more
    let cold := expect "compiled 34, loaded 0, refused 0" (← run (env #[]))
    let warm := expect "compiled 0, loaded 34, refused 0" (← run (env #[]))
    -- every library takes the place of the next one: each holds a text, of another kernel
    let libs ← libraries cache
    let bytes ← libs.mapM IO.FS.readBinFile
    for i in List.range libs.size do IO.FS.writeBinFile libs[i]! bytes[(i + 1) % libs.size]!
    let swapped := expect "compiled 34, loaded 0, refused 34" (← run (env #[]))
    for l in ← libraries cache do IO.FS.writeFile l "not a library"
    let broken := expect "compiled 34, loaded 0, refused 34" (← run (env #[]))
    let portable := expect "compiled 34, loaded 0" (← run (env #[("NUMLEAN_JIT_TARGET", some "default")]))
    let none_ := expect " 0 by the JIT; compiled 0" (← run (env #[("NUMLEAN_CC", some "/nonexistent/cc")]))
    let off := expect " 0 by the JIT; compiled 0" (← run (env #[("NUMLEAN_JIT", some "off")]))
    let one := expect "loaded 34" (← run (env #[("NUMLEAN_THREADS", some "1")]))
    let seven := expect "loaded 34" (← run (env #[("NUMLEAN_THREADS", some "7")]))
    return cases [("an empty cache", cold), ("a full cache", warm), ("each library replaced by another", swapped),
      ("each library replaced by a text file", broken), ("NUMLEAN_JIT_TARGET=default", portable),
      ("no compiler", none_), ("NUMLEAN_JIT=off", off), ("1 thread", one), ("7 threads", seven)]
  finally IO.FS.removeDirAll cache

/-- A cache whose libraries lost their end: the process must compile again. -/
def truncated (_ : Unit) : IO Outcome := do
  let cache ← freshDir
  try
    let env := #[("XDG_CACHE_HOME", some cache.toString)]
    let _ ← run env
    let libs ← libraries cache
    let bytes ← libs.mapM IO.FS.readBinFile
    let mut bad : List String := []
    for part in [0, 1, 4, 8, 12, 15] do
      for (l, b) in libs.zip bytes do IO.FS.writeBinFile l (b.extract 0 (b.size * part / 16))
      match ← run env with
      | .holds _ => pure ()
      | o => bad := bad ++ [s!"{part}/16 of each file: {o.detail}"]
    return if bad.isEmpty then .holds "0 to 15 sixteenths of each library: compiled again" else .refuted s!"{bad}"
  finally IO.FS.removeDirAll cache

/-! ### Compilers with other flags -/

/-- A C compiler that adds `$NF_FLAGS` to what it is called with. -/
def wrapper (dir : System.FilePath) (cc : String) : IO String := do
  let f := dir / "cc.sh"
  IO.FS.writeFile f s!"#!/bin/sh\nexec {cc} \"$@\" $NF_FLAGS\n"
  IO.setAccessRights f { user := { read := true, write := true, execution := true } }
  return f.toString

def hasProgram (cc : String) : IO Bool := do
  try return (← IO.Process.output { cmd := cc, args := #["--version"] }).exitCode == 0 catch _ => return false

/-- The flags of a compiler that change what floating-point operations compute (and some that must not). -/
def flagsOf : String → List String
  | "gcc" => ["", "-O0", "-ffast-math", "-funsafe-math-optimizations", "-fassociative-math -fno-signed-zeros -fno-trapping-math",
      "-freciprocal-math", "-fno-signed-zeros", "-ffinite-math-only", "-ffp-contract=fast", "-fno-math-errno",
      "-fsingle-precision-constant", "-mfpmath=387", "-mrecip", "-fexcess-precision=fast", "-frounding-math",
      "-fno-trapping-math", "-fwrapv", "-mpc32", "-mno-sse2 -mfpmath=387"]
  | _ => ["", "-O0", "-ffast-math", "-funsafe-math-optimizations", "-fassociative-math -fno-signed-zeros -fno-trapping-math",
      "-freciprocal-math", "-fno-signed-zeros", "-ffinite-math-only", "-ffp-contract=fast", "-fno-math-errno",
      "-fapprox-func", "-fno-honor-nans", "-fno-honor-infinities", "-ffp-model=fast", "-ffp-model=aggressive", "-mrecip=all",
      "-fdenormal-fp-math=positive-zero", "-fdenormal-fp-math=preserve-sign", "-fveclib=libmvec -fno-math-errno",
      "-ffp-eval-method=double", "-cl-single-precision-constant", "-fno-trapping-math", "-fwrapv"]

def flagTest (cc : String) (flags : List String) (_ : Unit) : IO Outcome := do
  unless ← hasProgram cc do return .skipped s!"no {cc}"
  let dir ← freshDir
  try
    let w ← wrapper dir cc
    let mut right : List String := []
    let mut stops : List String := []
    let mut refused : List String := []
    let mut wrong : List String := []
    for f in flags do
      let show' := if f.isEmpty then "no flag" else f
      match ← inner "jit/inner/battery" #[("NUMLEAN_CC", some w), ("NF_FLAGS", some f), ("XDG_CACHE_HOME", none), ("HOME", none)] with
      | none => stops := stops ++ [show']
      | some (.holds d) =>
        if (d.splitOn " 0 by the JIT").length > 1 then refused := refused ++ [show'] else right := right ++ [show']
      | some o => wrong := wrong ++ [s!"{show'}: {o.detail}"]
    let summary := s!"the right bits with {right}; the compiler refuses {refused}; the program stops with {stops}"
    return if wrong.isEmpty then .holds summary else .refuted s!"other bits with {wrong}; {summary}"
  finally IO.FS.removeDirAll dir

/-! ### The disk cache -/

/-- The battery by a compiler with one set of flags, then by the same compiler with another: what the second finds. -/
def cacheEnvironment (_ : Unit) : IO Outcome := do
  let some cc ← ["clang", "gcc"].findM? (hasProgram ·) | return .skipped "no clang, no gcc"
  let dir ← freshDir
  try
    let w ← wrapper dir cc
    let env (f : String) : Array (String × Option String) :=
      #[("NUMLEAN_CC", some w), ("NF_FLAGS", some f), ("XDG_CACHE_HOME", some (dir / "cache").toString)]
    IO.FS.createDirAll (dir / "cache")
    IO.setAccessRights (dir / "cache") { user := { read := true, write := true, execution := true } }
    let _ ← inner "jit/inner/battery" (env "-O0")
    match ← inner "jit/inner/battery" (env "") with
    | some (.holds d) =>
      if (d.splitOn "loaded 0").length > 1 then return .holds s!"{cc}: the second process compiled again: {d}"
      return .refuted s!"the compiler is a script that reads a variable; the libraries of one value are loaded under another: {d}"
    | some o => return o
    | none => return .error "the program stopped"
  finally IO.FS.removeDirAll dir

def ownerOnly (d : System.FilePath) : IO Unit := do
  IO.FS.createDirAll d
  IO.setAccessRights d { user := { read := true, write := true, execution := true } }

def everybody (d : System.FilePath) : IO Unit := do
  IO.FS.createDirAll d
  let rwx : IO.AccessRight := { read := true, write := true, execution := true }
  IO.setAccessRights d { user := rwx, group := rwx, other := rwx }

/-- `dirPrivate` of the path in `NF_PATH`, in a process with a directory of its own. -/
def privateInner (_ : Unit) : IO Outcome := do
  return .holds (toString (← Host.Jit.dirPrivate ((← IO.getEnv "NF_PATH").getD "")))

/-- Directories that others can replace: each must be refused. -/
def privateDirectory (_ : Unit) : IO Outcome := do
  let dir ← freshDir
  try
    -- `open` is writable by everybody, and not sticky: whoever is let in can rename what it holds
    everybody (dir / "open")
    ownerOnly (dir / "open" / "cache" / "jit")
    ownerOnly (dir / "open" / "cache")
    ownerOnly (dir / "mine" / "cache")
    ownerOnly (dir / "mine")
    let link ← IO.Process.output { cmd := "ln", args := #["-s", (dir / "open" / "cache").toString, (dir / "mine" / "link").toString] }
    if link.exitCode != 0 then return .error "ln -s"
    let ask (path : String) (cwd : System.FilePath := dir) : IO String := do
      return ((← inner "jit/inner/private" #[("NF_PATH", some path)] cwd).map (·.detail)).getD "?"
    let control := (← ask (dir / "mine" / "cache").toString, ← ask (dir / "open" / "cache" / "jit").toString)
    if control != ("true", "false") then return .error s!"controls: {control}"
    let rel ← ask "cache" (dir / "open")
    let sym ← ask (dir / "mine" / "link" / "jit").toString
    let mut bad : List String := []
    if rel == "true" then bad := bad ++ ["the relative path `cache`, whose directory above everybody can write"]
    if sym == "true" then bad := bad ++ ["`mine/link/jit`, where `link` is a symbolic link to a directory inside one that everybody can write"]
    return if bad.isEmpty then .holds "a relative path and a path through a symbolic link, below a directory that everybody can write: refused"
      else .refuted s!"private, says dirPrivate: {bad}"
  finally IO.FS.removeDirAll dir

/-! ### Constants of the logic that are settings of the process -/

/-- The kernel of the constants. -/
def servedKernel : Kernel := mulAddK.toKernel

def constants (_ : Unit) : IO Outcome := do
  return .holds s!"{Host.Jit.kernelServed (R := Float) hostScalar64 servedKernel}|{Host.Jit.theTarget ()}|{Host.Par.cap ()}"

/-- One constant in two processes. -/
def constant (i : Nat) (what : String) (envs : List (String × Array (String × Option String))) (_ : Unit) : IO Outcome := do
  let mut seen : List (String × String) := []
  for (s, env) in envs do
    match ← inner "jit/inner/constants" env with
    | some (.holds d) => seen := seen ++ [(s, (d.splitOn "|").getD i "?")]
    | some o => return o
    | none => return .error "the program stopped"
  let vals := (seen.map (·.2)).eraseDups
  return if vals.length ≤ 1 then .holds s!"{what} is {vals} in every process"
    else .refuted s!"{what} is one constant of the logic, and {", ".intercalate (seen.map fun (s, v) => s!"\"{v}\" with {s}")}"

/-! ### First launches at once -/

/-- Twelve tasks launch the same kernels for the first time at once. -/
def concurrent (_ : Unit) : IO Outcome := do
  let n := 300
  let one (salt : Nat) : List (String × Outcome) := Id.run do
    let x := floats64 n salt
    let y := floats64 n (salt + 1)
    let mut os : List (String × Outcome) := []
    for r in [2, 3, 4, 5, 6, 7] do
      if let some c64 := powF.host64 r then os := os ++ [(s!"x ^ {r}", binary p64 (powF r) c64 rfl rfl x y)]
    return os ++ [("a b + a", binary p64 mulAddK mulAddK.host64 rfl rfl x y), ("sin + cos", binary p64 sinCosK sinCosK.host64 rfl rfl x y)]
  let tasks := (List.range 12).map fun i => Task.spawn (prio := .dedicated) fun _ => one (i % 5)
  let os := tasks.flatMap (·.get)
  let compiled ← Host.Jit.count 0
  match cases os with
  | .holds _ => return if compiled == 8 then .holds s!"{os.length} launches of 8 kernels from 12 tasks, 8 compilations"
      else .refuted s!"{compiled} compilations of 8 kernels"
  | o => return o

def concurrentTest (_ : Unit) : IO Outcome := do
  let dir ← freshDir
  try return (← inner "jit/inner/concurrent" #[("XDG_CACHE_HOME", some dir.toString)]).getD (.error "stopped")
  finally IO.FS.removeDirAll dir

/-! ### The tests -/

def mk (loc name : String) (layer : Layer) (gap : Gap) (target : Target) (breaks : Option Lean.Name) (doc : String)
    (run : Unit → IO Outcome) (assumes : Option String := none) : Test :=
  { name := "jit/" ++ name, target, breaks, layer, gap, doc, run, loc, assumes }

def hidden : List Test := [
  mk here% "inner/battery" .exactCore Gaps.jit (target% Host.Jit.Prepared.launch) none "The launches of the battery in this process." battery,
  mk here% "inner/private" .plumbing Gaps.jit (target% Host.Jit.dirPrivate) none "dirPrivate of NF_PATH." privateInner,
  mk here% "inner/constants" .plumbing Gaps.processConstants (target% Host.Jit.kernelServed) none "The constants in this process." constants,
  mk here% "inner/concurrent" .exactCore Gaps.jit (target% Host.Jit.Prepared.launch) none "Concurrent first launches in this process." concurrent]

def tests : List Test := [
  mk here% "settings" .exactCore Gaps.jit (target% Host.Jit.Prepared.launch) (some ``Host.Jit.Lemmas.launch_eq)
    "Thirty-four launches by the JIT against the semantics in processes with an empty cache, a full one, one whose libraries were \
    exchanged among the kernels, overwritten with text; with the portable target, no compiler, NUMLEAN_JIT=off, \
    1 and 7 threads; and how many kernels each process compiled, loaded and refused." settings,
  mk here% "flags/clang" .exactCore Gaps.compileFlags (target% Host.Jit.Prepared.launch) (some ``Host.Jit.Lemmas.launch_eq)
    "The launches with NUMLEAN_CC a script that adds a flag to clang, one process per flag (contraction, reassociation, \
    reciprocals, no NaNs, approximate functions, flushed subnormals, vector functions, …): the text must refuse to compile, stop \
    the program, or give the bits of the semantics." (flagTest "clang" (flagsOf "clang"))
    (assumes := some "a C compiler with a flag that NumLean does not pass"),
  mk here% "flags/gcc" .exactCore Gaps.compileFlags (target% Host.Jit.Prepared.launch) (some ``Host.Jit.Lemmas.launch_eq)
    "The same with flags of GCC." (flagTest "gcc" (flagsOf "gcc"))
    (assumes := some "a C compiler with a flag that NumLean does not pass"),
  mk here% "cache/truncated" .plumbing Gaps.jit (target% Host.Jit.loadChecked) none
    "The battery on a cache whose libraries hold only their first 0, 1, 4, 8, 12, 15 sixteenths (a machine that stopped before \
    the file was on the disk: the library is renamed into the cache without an fsync): the process must compile again."
    truncated (assumes := some "a library of the cache that lost its end"),
  mk here% "cache/environment" .plumbing Gaps.jit (trusted% Host.Jit.diskKey "the key of a library on the disk") none
    "The compiler is a script that reads its flags from a variable: a process with the variable set to -O0 fills the cache, a \
    process without it must not load those libraries." cacheEnvironment
    (assumes := some "a compiler whose output depends on its environment"),
  mk here% "cache/private-directory" .plumbing Gaps.jit (target% Host.Jit.dirPrivate) none
    "dirPrivate, \"it and every directory above it are owned by the user or by root and writable by their owner only\", on a \
    relative path whose directory everybody can write, and on a path through a symbolic link into one." privateDirectory
    (assumes := some "another user of the machine, and a cache directory named by a relative path or through a link"),
  { mk here% "constants/kernel-served" .plumbing Gaps.processConstants (target% Host.Jit.kernelServed) none
      "Host.Jit.kernelServed hostScalar64 k, a Bool of the logic, in a process with a C compiler, one without and one with \
      NUMLEAN_JIT=off: one value." (constant 0 "kernelServed hostScalar64 k" [("the default", #[]), ("no compiler", #[("NUMLEAN_CC", some "/nonexistent/cc")]),
        ("NUMLEAN_JIT=off", #[("NUMLEAN_JIT", some "off")])])
    with certified := some "Certified.KernelServed" },
  mk here% "constants/target" .plumbing Gaps.processConstants (target% Host.Jit.theTarget) none
    "Host.Jit.theTarget (), a String of the logic, with and without NUMLEAN_JIT_TARGET=default."
    (constant 1 "theTarget ()" [("the default", #[]), ("NUMLEAN_JIT_TARGET=default", #[("NUMLEAN_JIT_TARGET", some "default")])]),
  mk here% "constants/par-cap" .plumbing Gaps.processConstants (target% Host.Par.cap) none
    "Host.Par.cap (), a UInt32 of the logic, with NUMLEAN_THREADS=1 and NUMLEAN_THREADS=7."
    (constant 2 "Par.cap ()" [("NUMLEAN_THREADS=1", #[("NUMLEAN_THREADS", some "1")]), ("NUMLEAN_THREADS=7", #[("NUMLEAN_THREADS", some "7")])]),
  mk here% "concurrent" .exactCore Gaps.jit (target% Host.Jit.Prepared.launch) (some ``Host.Jit.Lemmas.launch_eq)
    "Twelve tasks launch eight kernels for the first time at once, on an empty cache, against the semantics: one compilation \
    per kernel." concurrentTest]

end NumLeanNativeFalse.JitTests
