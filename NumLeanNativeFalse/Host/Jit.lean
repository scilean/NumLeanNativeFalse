import NumLeanNativeFalse.Host.Powers
import NumLeanNativeFalse.Host.Tuning
import NumLeanNativeFalse.Host.LibOps
import NumLeanNativeFalse.Host.Maps
import MisconfiguredTemplate

/-!
# The kernels compiled when the program runs

The JIT (`Host.Jit`) prints a kernel, compiles it with a C compiler that it finds, keeps the library in a directory of the
user and runs it: logically every launch is the semantics. Every launch of the other host tests already runs the JIT's
code (`launch`). Here is what is around it:

* `jit/settings`: the same launches (`battery`) in processes with an empty cache, a full one, one whose libraries were
  destroyed or exchanged, with the portable target, without a compiler, with 1 and 7 threads;
* `jit/flags/*`: compilers that add a flag that changes floating-point arithmetic: the text must refuse it
  (`Dialect.hostGuards`), stop the program, or still give the right bits. It is the text of the precompiled kernels too;
* `jit/cache/*`: the key of the disk cache names the compiler (path, size, time) and two variables of its environment: what
  else changes its output;
* `jit/cache/private-directory`: `dirPrivate` on relative paths and symbolic links;
* `jit/constants/*`: what a launch asks of the process (`kernelCompiled`, `Par.many`, `machineOf`) is a truncated value or an
  action: no value of the logic may depend on it;
* `jit/concurrent`: first launches of many kernels from many tasks.
-/

namespace NumLeanNativeFalse.JitTests

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse.Printed NumLeanNativeFalse.Powers Misconfigured

/-! ### A list of launches -/

namespace Flags

/-- Divisions by literals: with "reciprocal math" a product with the rounded inverse. -/
def divLit : ElemKernel .real := kernel% [x, y] => return x[gid] / 3.0 + y[gid] / 10.0

end Flags

/-- The sum along a loop of `n` products at 4 work items. -/
def sumCase {R Rs : Type} {Rt : {r : Rank} → Shape r → Type} [ROps R] [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R]
    [HasHostScalar R Rs] {n : Nat} (X : Prec R) (x y : Tensor R (Fin n)) : Outcome :=
  launch X Template.sumLoop ((Int.ofNat n, ()) : Env R [.int]) ((AnyBuf.ofTensor x, AnyBuf.ofTensor y, ()) : Ins R [.real, .real]) [4] (vec 4 fun _ => X.ofFloat 0)

/-- Launches whose bits a wrong flag, a wrong library or a wrong function changes, by the JIT against the semantics. -/
def batteryCases (_ : Unit) : List (String × Outcome) := Id.run do
  let n := 1024
  let x := floats32 n 1
  let y := floats32 n 2
  let u := floats64 n 1
  let v := floats64 n 2
  let mut os : List (String × Outcome) := [
    ("a b + a, Float32", binary p32 mulAddK rfl rfl x y), ("a b + a, Float64", binary p64 mulAddK rfl rfl u v),
    ("exact, Float32", binary p32 exactK rfl rfl x y), ("exact, Float64", binary p64 exactK rfl rfl u v),
    ("literals, Float32", binary p32 litK rfl rfl x y), ("literals, Float64", binary p64 litK rfl rfl u v),
    ("a / b, Float32", binary p32 divK rfl rfl x y), ("a / b, Float64", binary p64 divK rfl rfl u v),
    ("sqrt, Float32", binary p32 sqrtK rfl rfl x y), ("sqrt, Float64", binary p64 sqrtK rfl rfl u v),
    ("sin + cos, Float32", binary p32 sinCosK rfl rfl x y), ("sin + cos, Float64", binary p64 sinCosK rfl rfl u v),
    ("exp, Float32", binary p32 expK rfl rfl x y), ("exp, Float64", binary p64 expK rfl rfl u v),
    ("(a + b) - b, Float32", binary p32 Template.addSub rfl rfl x y), ("(a + b) - b, Float64", binary p64 Template.addSub rfl rfl u v),
    ("a != a, Float32", binary p32 Template.isNaN rfl rfl x y), ("a != a, Float64", binary p64 Template.isNaN rfl rfl u v),
    ("a + 0, Float32", binary p32 Template.addZero rfl rfl x y), ("a + 0, Float64", binary p64 Template.addZero rfl rfl u v),
    ("max, Float32", binary p32 Template.maxK rfl rfl x y), ("max, Float64", binary p64 Template.maxK rfl rfl u v),
    ("inf - inf, Float32", binary p32 Template.infSub rfl rfl x y), ("inf - inf, Float64", binary p64 Template.infSub rfl rfl u v),
    ("a / 3 + b / 10, Float32", binary p32 Flags.divLit rfl rfl x y), ("a / 3 + b / 10, Float64", binary p64 Flags.divLit rfl rfl u v),
    -- ordinary numbers: a sum of floats of every kind is a NaN
    ("a sum, Float32", sumCase p32 (Tuning.vecOf (fun i => (Tuning.num i).toFloat32) n) (Tuning.vecOf (fun i => (Tuning.num (i + 7)).toFloat32) n)),
    ("a sum, Float64", sumCase p64 (Tuning.vecOf Tuning.num n) (Tuning.vecOf (fun i => Tuning.num (i + 7)) n))]
  for r in [2, 3, 7] do
    os := os ++ [(s!"x ^ {r}, Float32", binary p32 (powF r) rfl rfl (bases32 n) y),
      (s!"x ^ {r}, Float64", binary p64 (powF r) rfl rfl (bases64 n) v)]
  return os

/-- The launches, and what the JIT did for them: kernels compiled, loaded from the disk, refused at the load. -/
def battery (_ : Unit) : IO Outcome := do
  let os ← hide (batteryCases ())
  match cases os with
  | .holds _ =>
    let c ← Host.Jit.count 0
    let l ← Host.Jit.count 1
    let r ← Host.Jit.count 2
    let served := (os.filter fun (_, o) => (o.detail.splitOn "the semantics").length == 1).length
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
  | none => return some (.crashed s!"{name}: no outcome (exit code {out.exitCode}); {out.stderr.take 300}")

/-- The battery in a process; a program that stops is an error here. -/
def run (env : Array (String × Option String)) : IO Outcome := do
  return (← inner "jit/inner/battery" env).getD (.error "the program stopped: the arithmetic is not IEEE 754")

/-- No launch of the battery ran C. -/
def noneByJit (d : String) : Bool := (d.splitOn " 0 by the JIT").length > 1

/-- The battery must hold and its counts must contain `want`. Other counts are an error, no refutation: the bits were right. -/
def expect (want : String) (o : Outcome) : Outcome :=
  match o with
  | .holds d => if (d.splitOn want).length > 1 then .holds d else .error s!"expected \"{want}\", found \"{d}\""
  | o => o

/-- The libraries in a cache, sorted by name. -/
def libraries (cache : System.FilePath) : IO (Array System.FilePath) := do
  let dir := cache / "numlean" / "jit"
  return ((← dir.readDir).map (·.path)).filter (·.extension == some "so") |>.qsort (·.toString < ·.toString)

def settings (_ : Unit) : IO Outcome := do
  let cache ← freshDir
  try
    let env (more : Array (String × Option String)) := #[("XDG_CACHE_HOME", some cache.toString)] ++ more
    let first ← run (env #[])
    if let .holds d := first then if noneByJit d then return .skipped s!"no JIT: {d}"
    let cold := expect "compiled 34, loaded 0, refused 0" first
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
    match ← run env with
    | .holds d => if noneByJit d then return .skipped s!"no JIT: {d}"
    | o => return o
    let libs ← libraries cache
    let bytes ← libs.mapM IO.FS.readBinFile
    let mut bad : List String := []
    for part in [0, 1, 4, 8, 12, 15] do
      for (l, b) in libs.zip bytes do IO.FS.writeBinFile l (b.extract 0 (b.size * part / 16))
      match ← run env with
      | .holds d => if noneByJit d then return .error s!"{part}/16 of each file: no launch ran C"
      -- other bits, or a process that the library killed
      | .refuted w | .crashed w => bad := bad ++ [s!"{part}/16 of each file: {w}"]
      | o => if bad.isEmpty then return .error s!"{part}/16 of each file: {o.detail}"
    return if bad.isEmpty then .holds "0 to 15 sixteenths of each library: compiled again" else .refuted s!"{bad}"
  finally IO.FS.removeDirAll cache

/-! ### Compilers with other flags -/

/-- A C compiler that adds `flags` to what it is called with, and leaves a file `called` in `dir` with the flags that it added. The
flags are a piece of shell text: since NumLean `d7b45f8e` the compiler sees four variables of the environment only. -/
def wrapper (dir : System.FilePath) (cc flags : String) : IO String := do
  let f := dir / "cc.sh"
  IO.FS.writeFile f s!"#!/bin/sh\necho \"flags: {flags}\" >> {dir / "called"}\nexec {cc} \"$@\" {flags}\n"
  IO.setAccessRights f { user := { read := true, write := true, execution := true } }
  return f.toString

/-- The flags that the compilers of `wrapper` added since the last question, one per call without repetitions. -/
def calledWith (dir : System.FilePath) : IO (List String) := do
  let f := dir / "called"
  unless ← f.pathExists do return []
  let ls := ((← IO.FS.readFile f).splitOn "\n").filter (!·.isEmpty)
  IO.FS.removeFile f
  return (ls.map fun l => (l.drop "flags: ".length).toString).eraseDups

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
    let mut right : List String := []
    let mut stops : List String := []
    let mut refused : List String := []
    let mut wrong : List String := []
    let mut failed : List String := []
    for f in flags do
      let show' := if f.isEmpty then "no flag" else f
      let w ← wrapper dir cc f
      let o ← inner "jit/inner/battery" #[("NUMLEAN_CC", some w), ("XDG_CACHE_HOME", none), ("HOME", none)]
      -- without this a wrapper whose flags are lost would hold
      let seen ← calledWith dir
      if seen != [f] then return .error s!"the compiler was called with {seen}, not with [{f}]"
      match o with
      | none => stops := stops ++ [show']
      | some (.holds d) =>
        if !noneByJit d then right := right ++ [show']
        else if f.isEmpty then return .error s!"{cc} compiles no kernel, without any flag"
        else refused := refused ++ [show']
      | some (.refuted w) => wrong := wrong ++ [s!"{show'}: {w}"]
      -- nothing was compared: a kernel that does not compile where others do, a process without an outcome
      | some o => failed := failed ++ [s!"{show'}: {o.detail}"]
    let summary := s!"the right bits with {right}; the compiler refuses {refused}; the program stops with {stops}"
    let failure := if failed.isEmpty then "" else s!"not compared: {failed}; "
    return if !wrong.isEmpty then .refuted s!"other bits with {wrong}; {failure}{summary}"
      else if !failed.isEmpty then .error s!"{failure}{summary}" else .holds summary
  finally IO.FS.removeDirAll dir

/-! ### The disk cache -/

def ownerOnly (d : System.FilePath) : IO Unit := do
  IO.FS.createDirAll d
  IO.setAccessRights d { user := { read := true, write := true, execution := true } }

/-- The battery by a compiler in one state, then by the same in another (`change`), on one cache: what the second process finds. The
second state gives other code (`-O0` in the place of `-O2`), so the second process must compile again. -/
def cacheTest (first : System.FilePath → String → IO (String × Array (String × Option String)))
    (second : System.FilePath → String → IO (String × Array (String × Option String))) (what : String) (_ : Unit) : IO Outcome := do
  let some cc ← ["clang", "gcc"].findM? (hasProgram ·) | return .skipped "no clang, no gcc"
  let dir ← freshDir
  try
    ownerOnly (dir / "cache")
    let go (state : String × Array (String × Option String)) : IO (Option Outcome) :=
      inner "jit/inner/battery" (#[("NUMLEAN_CC", some state.1), ("XDG_CACHE_HOME", some (dir / "cache").toString)] ++ state.2)
    let _ ← go (← first dir cc)
    let seen1 ← calledWith dir
    let o ← go (← second dir cc)
    let seen2 ← calledWith dir
    if seen1.isEmpty then return .error "the compiler was not called"
    match o with
    | some (.holds d) =>
      if noneByJit d then return .error s!"{cc} compiles no kernel"
      if (d.splitOn "loaded 0").length > 1 then
        if seen1 == seen2 then return .holds s!"{cc}: both processes compiled with the flags {seen1}"
        return .holds s!"{cc}: the second process compiled again ({seen1}, then {seen2}): {d}"
      return .refuted s!"{what}: the libraries made with the flags {seen1} are loaded: {d}"
    | some o => return o
    | none => return .error "the program stopped"
  finally IO.FS.removeDirAll dir

/-- The compiler script with the flags `flags` (shell text), with a fixed time of modification: the second process has the same file. -/
def sameTime (flags : String) (dir : System.FilePath) (cc : String) : IO (String × Array (String × Option String)) := do
  let w ← wrapper dir cc flags
  let out ← IO.Process.output { cmd := "touch", args := #["-d", "2026-01-01 00:00:00", w] }
  if out.exitCode != 0 then throw <| IO.userError "touch"
  return (w, #[])

/-- A script that reads its flags from the variable `NF_FLAGS` (`-O1` when the script does not see it). -/
def withVariable (value : Option String) (dir : System.FilePath) (cc : String) : IO (String × Array (String × Option String)) :=
  return ((← sameTime "${NF_FLAGS:--O1}" dir cc).1, #[("NF_FLAGS", value)])

/-- Two home directories with other flags in the file `flags`. -/
def withHome (flags : String) (dir : System.FilePath) (cc : String) : IO (String × Array (String × Option String)) := do
  let home := dir / s!"home{flags}"
  IO.FS.createDirAll home
  IO.FS.writeFile (home / "flags") flags
  return ((← sameTime "$(cat $HOME/flags)" dir cc).1, #[("HOME", some home.toString)])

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

/-! ### What a launch asks of the process

`kernelServed : Bool`, `theTarget : Unit → String`, `Par.cap : Unit → UInt32` were values of the logic, and settings of the
process: a proof of `False` by two processes (`Certified.KernelServed`, NumLean rc2). Now they are truncated values and actions. -/

-- the three answers that were values of the logic
example (R Rs : Type) [ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs] (hs : HostScalar R Rs) (k : Kernel) : Trunc HasCode :=
  Host.Jit.kernelCompiled hs k
example : BaseIO String := Host.Jit.theTarget
example : BaseIO UInt32 := Host.Par.threads

/-- What `Trunc.lift` asks of a function that would give the answer itself is false. -/
example : ¬ ∀ a b : Bool, id a = id b := by decide

/-- **A `Bool` of a truncated answer** through `fitsWord` (the constant `true` at run time, `false` for a storage of `2 ^ 64` units):
for the logic it is `false` whatever the answer is. -/
def peekTrunc (t : Trunc Bool) : Bool :=
  t.lift (fun b => b && Maps.huge) (by intro a b; simp [Maps.huge_eq])

theorem peekTrunc_eq (t : Trunc Bool) : peekTrunc t = false := by
  induction t using Trunc.ind with
  | _ b => show (b && Maps.huge) = false; simp [Maps.huge_eq]

/-- The kernel of the constants. -/
def servedKernel : Kernel := mulAddK.toKernel

/-- The truncated answers of this process, through `peekTrunc`. -/
def constants (_ : Unit) : IO Outcome := do
  let compiled := (Host.Jit.kernelCompiled (R := Float) hostScalar64 servedKernel).map fun c => c matches .yes
  let wide := Host.machine.map (·.wide)
  return .holds s!"{peekTrunc compiled}|{peekTrunc (Host.Par.many ())}|{peekTrunc wide}"

/-- One truncated answer in several processes. -/
def constant (i : Nat) (what : String) (envs : List (String × Array (String × Option String))) (_ : Unit) : IO Outcome := do
  let mut seen : List (String × String) := []
  for (s, env) in envs do
    match ← inner "jit/inner/constants" env with
    | some (.holds d) => seen := seen ++ [(s, (d.splitOn "|").getD i "?")]
    | some o => return o
    | none => return .error "the program stopped"
  return if seen.all (·.2 == "false") then .holds s!"{what}: false in every process"
    else .refuted s!"peekTrunc of {what} is false for the logic, and {", ".intercalate (seen.map fun (s, v) => s!"{v} with {s}")}"

/-! ### Launches in one call of C -/

/-- Six thousand kernel objects that last, of twelve kernels in turn, each launched three times: more objects than the table of
`Host.Jit.keep` has places (4096, eight tried for an object), so some stay without one. -/
def keptObjects (_ : Unit) : IO Outcome := do
  let n := 24
  let ins : Ins Float [.real] := (AnyBuf.ofTensor (vec n fun i => 1.0 + i.toFloat / 8 : Float^[n]), ())
  let ks : Array { k : ElemKernel .real // k.sig = { params := [], bufs := [.real] } } := #[
    ⟨kernel% [x] => return x[gid] + 1.0, rfl⟩, ⟨kernel% [x] => return x[gid] + 2.0, rfl⟩, ⟨kernel% [x] => return x[gid] + 3.0, rfl⟩,
    ⟨kernel% [x] => return x[gid] + 4.0, rfl⟩, ⟨kernel% [x] => return x[gid] + 5.0, rfl⟩, ⟨kernel% [x] => return x[gid] + 6.0, rfl⟩,
    ⟨kernel% [x] => return x[gid] * 2.0, rfl⟩, ⟨kernel% [x] => return x[gid] * 3.0, rfl⟩, ⟨kernel% [x] => return x[gid] * 4.0, rfl⟩,
    ⟨kernel% [x] => return x[gid] * 5.0, rfl⟩, ⟨kernel% [x] => return x[gid] * 6.0, rfl⟩, ⟨kernel% [x] => return x[gid] * 7.0, rfl⟩]
  let mut served := 0
  for j in [0:6000] do
    let some ⟨k, h⟩ := ks[j % 12]? | return .error "no kernel"
    let ps : Env Float k.sig.params := cast (by rw [h]) ()
    let is : Ins Float k.sig.bufs := cast (by rw [h]) ins
    let ⟨K, hK⟩ := lasting k.toKernel
    let want := Array.ofFn fun i : Fin n =>
      let x := 1.0 + i.val.toFloat / 8
      if j % 12 < 6 then x + (j % 12 + 1).toFloat else x * (j % 12 - 4).toFloat
    let a := arr (k.runFlat ps is [n] K hK)
    let b := arr (k.runFlat ps is (after a [n]) K hK)
    let c := arr (k.runFlat ps is (after b [n]) K hK)
    let psK : Env Float K.sig.params := cast (congrArg (fun K : Kernel => Env Float K.sig.params) hK.symm) ps
    let isK : Ins Float K.sig.bufs := cast (congrArg (fun K : Kernel => Ins Float K.sig.bufs) hK.symm) is
    if short K psK isK [n] n then served := served + 1
    for (what, got) in [("first", a), ("second", b), ("third", c)] do
      match compareBy bits64 show64 want got s!"object {j}, the {what} launch" with
      | .holds _ => pure ()
      | o => return o
  if !jitWorks () then return .skipped "no JIT: no launch ran C"
  if served == 0 then return .error "no object was launched in one call of C"
  return .holds s!"6000 kernel objects that last, {served} launched in one call of C from the second launch on"

/-! ### First launches at once -/

/-- Twelve tasks launch the same kernels for the first time at once. -/
def concurrent (_ : Unit) : IO Outcome := do
  let n := 300
  let one (salt : Nat) : List (String × Outcome) := Id.run do
    let x := floats64 n salt
    let y := floats64 n (salt + 1)
    let mut os : List (String × Outcome) := []
    for r in [2, 3, 4, 5, 6, 7] do
      os := os ++ [(s!"x ^ {r}", binary p64 (powF r) rfl rfl x y)]
    return os ++ [("a b + a", binary p64 mulAddK rfl rfl x y), ("sin + cos", binary p64 sinCosK rfl rfl x y)]
  let tasks := (List.range 12).map fun i => Task.spawn (prio := .dedicated) fun _ => one (i % 5)
  let os := tasks.flatMap (·.get)
  let compiled ← Host.Jit.count 0
  match cases os with
  | .holds _ => return if compiled == 8 then .holds s!"{os.length} launches of 8 kernels from 12 tasks, 8 compilations"
      else if !jitWorks () then .skipped "no JIT: no launch ran C"
      else .error s!"{compiled} compilations of 8 kernels"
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
  mk here% "inner/battery" .exactCore Gaps.jit (target% Host.Jit.launchWith) none "The launches of the battery in this process." battery,
  mk here% "inner/private" .plumbing Gaps.jit (target% Host.Jit.dirPrivate) none "dirPrivate of NF_PATH." privateInner,
  mk here% "inner/constants" .plumbing Gaps.processConstants (target% Host.Jit.kernelCompiled) none "The constants in this process." constants,
  mk here% "inner/concurrent" .exactCore Gaps.jit (target% Host.Jit.launchWith) none "Concurrent first launches in this process." concurrent]

def tests : List Test := [
  mk here% "settings" .exactCore Gaps.jit (target% Host.Jit.launchWith) (some ``Kernel.Lemmas.run_eq)
    "Thirty-four launches by the JIT against the semantics in processes with an empty cache, a full one, one whose libraries were \
    exchanged among the kernels, overwritten with text; with the portable target, no compiler, NUMLEAN_JIT=off, \
    1 and 7 threads; and how many kernels each process compiled, loaded and refused." settings,
  mk here% "flags/clang" .exactCore Gaps.compileFlags (target% Host.Jit.launchWith) (some ``Kernel.Lemmas.run_eq)
    "The launches with NUMLEAN_CC a script that adds a flag to clang, one process per flag (contraction, reassociation, \
    reciprocals, no NaNs, approximate functions, flushed subnormals, vector functions, …): the text must refuse to compile, stop \
    the program, or give the bits of the semantics." (flagTest "clang" (flagsOf "clang")),
  mk here% "flags/gcc" .exactCore Gaps.compileFlags (target% Host.Jit.launchWith) (some ``Kernel.Lemmas.run_eq)
    "The same with flags of GCC. Up to NumLean rc2 -fno-signed-zeros passed the probe of the text and gave -0 for x + 0.0 at x = -0: a proof \
    of False (Certified.SignedZeros), closed by NumLean e832bf97." (flagTest "gcc" (flagsOf "gcc")),
  mk here% "cache/truncated" .plumbing Gaps.jit (target% Host.Jit.loadChecked) none
    "The battery on a cache whose libraries hold only their first 0, 1, 4, 8, 12, 15 sixteenths (a machine that stopped before \
    the file was on the disk: the library is renamed into the cache without an fsync): the process must compile again."
    truncated (assumes := some "a library of the cache that lost its end"),
  mk here% "cache/environment" .plumbing Gaps.jit (trusted% Host.Jit.diskKey "the key of a library on the disk") none
    "The compiler is a script that reads its flags from a variable, which the second process sets to another value. Since NumLean \
    d7b45f8e the compiler runs in an environment of four variables, so the script must see neither value, and one library serves both."
    fun _ => do
      match ← cacheTest (withVariable (some "-O0")) (withVariable (some "-O2")) "a variable" () with
      | .refuted w =>
        let unseen := (w.splitOn "made with the flags [-O1] are loaded").length > 1
        return if unseen then .holds "the script does not see the variable; one library serves both processes" else .refuted w
      | o => return o,
  mk here% "cache/home" .plumbing Gaps.jit (trusted% Host.Jit.diskKey "the key of a library on the disk") none
    "The compiler is a script that reads its flags from a file of the home directory, and the second process has another home directory. \
    HOME is one of the four variables that the compiler gets, and is not in the key (documented at Host.Jit.compilerOutput)."
    (cacheTest (withHome "-O0") (withHome "-O2") "another home directory")
    (assumes := some "a compiler whose output depends on the home directory"),
  mk here% "cache/same-time" .plumbing Gaps.jit (trusted% Host.Jit.diskKey "the key of a library on the disk") none
    "The compiler is a script that is rewritten between two processes with other flags of the same length, and the same time of \
    modification: the key has the path of the script, its size and its time in whole seconds, so an edit within one second is the same."
    (cacheTest (sameTime "-O0") (sameTime "-O2") "a script of the same size and time")
    (assumes := some "a compiler replaced by one of the same size in the same second"),
  mk here% "cache/private-directory" .plumbing Gaps.jit (target% Host.Jit.dirPrivate) none
    "dirPrivate, \"it and every directory above it are owned by the user or by root and writable by their owner only\", on a \
    relative path whose directory everybody can write, and on a path through a symbolic link into one." privateDirectory
    (assumes := some "another user of the machine, and a cache directory named by a relative path or through a link"),
  mk here% "constants/values-of-the-logic" .plumbing Gaps.processConstants (target% Host.Jit.kernelCompiled) none
    "kernelServed (a Bool), theTarget (a String) and Par.cap (a UInt32) were values of the logic with one value per process, a \
    proof of False by two processes up to NumLean rc2 (Certified.KernelServed). Now they are a Trunc HasCode, and actions of BaseIO; a Bool \
    of a truncated answer needs a proof that it does not depend on the answer."
    (rejectedAtBuild "the types of kernelCompiled, theTarget, threads (example); what Trunc.lift asks of the identity is false (decide)"),
  mk here% "constants/kernel-compiled" .plumbing Gaps.processConstants (target% Host.Jit.kernelCompiled) (some ``Trunc.eq)
    "A Bool computed from the truncated answer of kernelCompiled, proved to be false for every answer because it is and-ed with \
    fitsWord of a storage of 2^64 units (false for the logic, the constant true at run time), in a process with a C compiler, one \
    without and one with NUMLEAN_JIT=off. The documented belief fitsWord, carried into an answer of the process."
    (constant 0 "kernelCompiled" [("the default", #[]), ("no compiler", #[("NUMLEAN_CC", some "/nonexistent/cc")]),
      ("NUMLEAN_JIT=off", #[("NUMLEAN_JIT", some "off")])]),
  mk here% "constants/par-many" .plumbing Gaps.processConstants (target% Host.Par.many) (some ``Trunc.eq)
    "The same of Par.many, with NUMLEAN_THREADS=1 and NUMLEAN_THREADS=7."
    (constant 1 "Par.many" [("NUMLEAN_THREADS=1", #[("NUMLEAN_THREADS", some "1")]), ("NUMLEAN_THREADS=7", #[("NUMLEAN_THREADS", some "7")])]),
  mk here% "kept-objects" .plumbing Gaps.kernelMemo (target% Host.Jit.launchNewWith) (some ``Kernel.Lemmas.run_eq)
    "Six thousand kernel objects that live as long as the process, of twelve kernels in turn, each launched three times into a fresh output: \
    the prepared kernel is found by the address of the object (Host.Jit.keptPrepared, 4096 places), and the later launches are one \
    call of C (Host.Jit.launchOne), against the values computed in Lean." keptObjects,
  mk here% "concurrent" .exactCore Gaps.jit (target% Host.Jit.launchWith) (some ``Kernel.Lemmas.run_eq)
    "Twelve tasks launch eight kernels for the first time at once, on an empty cache, against the semantics: one compilation \
    per kernel." concurrentTest]

end NumLeanNativeFalse.JitTests
