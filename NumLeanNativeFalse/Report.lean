import NumLeanNativeFalse.Util
import NumLeanNativeFalse.Basic
import NumLeanOpenCL

/-!
# What a result file says about the machine

A result is about one combination of CPU, C compiler, C library, compile flags, and OpenCL device and driver. `Report.environment`
collects what identifies it; a field that cannot be found is the empty string.
-/

namespace NumLeanNativeFalse.Report

open Lean

/-- The C flags of this package (`moreLeancArgs` in `lakefile.lean`): keep the two in step. -/
def compileFlags : String := "-mfma -ffp-contract=off"

/-- The first line of the output of a command, or `""`. -/
def firstLine (cmd : String) (args : Array String) : IO String := do
  try
    let out ← IO.Process.output { cmd, args }
    let text := if out.stdout.trimAscii.isEmpty then out.stderr else out.stdout
    return ((text.splitOn "\n").headD "").trimAscii.toString
  catch _ => return ""

/-- The features of the CPU that a launch may depend on: a kernel compiled with `wide := "avx512f"` runs its second
build on a CPU that has it, and `-mfma` code needs FMA3. -/
def cpuFeatures : IO (List String) := do
  try
    let text ← IO.FS.readFile "/proc/cpuinfo"
    match (text.splitOn "\n").find? (·.startsWith "flags") with
    | some l =>
      let fs := (((l.splitOn ":").getD 1 "").splitOn " ").map (·.trimAscii.toString)
      return ["fma", "avx", "avx2", "avx512f", "avx512vl", "avx512bw", "avx512dq", "avx512_fp16", "f16c"].filter fs.contains
    | none => return []
  catch _ => return []

def cpuModel : IO String := do
  try
    let text ← IO.FS.readFile "/proc/cpuinfo"
    match (text.splitOn "\n").find? (·.startsWith "model name") with
    | some l => return (((l.splitOn ":").getD 1 "").trimAscii.toString)
    | none => return ""
  catch _ => firstLine "sysctl" #["-n", "machdep.cpu.brand_string"]

/-- The revisions of the packages, from `lake-manifest.json` in the current directory. -/
def packageRevs : IO (List (String × Json)) := do
  try
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile "lake-manifest.json"))
    let pkgs ← IO.ofExcept (j.getObjValAs? (Array Json) "packages")
    return pkgs.toList.filterMap fun p =>
      match p.getObjValAs? String "name", p.getObjValAs? String "rev" with
      | .ok n, .ok r => some (n, Json.str r)
      | _, _ => none
  catch _ => return []

/-- The selected OpenCL device, as NumLeanOpenCL describes it, or why there is none. -/
def deviceInfo : IO String := try NumLean.OpenCL.deviceInfo catch e => pure s!"no OpenCL device: {e}"

/-- Whether an OpenCL device can be used. `NATIVEFALSE_NO_DEVICE` set: no (a run of the host alone; since
NumLeanOpenCL `4996648` a selector that matches no device stops the program at its first device operation, so the
device tests must not start). -/
def hasDevice : IO Bool := do
  if (← IO.getEnv "NATIVEFALSE_NO_DEVICE").isSome then return false
  try return !(← NumLean.OpenCL.deviceNames).isEmpty catch _ => return false

def environment : IO Json := do
  let env (n : String) : IO Json := return Json.str ((← IO.getEnv n).getD "")
  let devices ← try NumLean.OpenCL.deviceNames catch _ => pure #[]
  let info ← if ← hasDevice then deviceInfo else pure "no OpenCL device (NATIVEFALSE_NO_DEVICE)"
  let dirty ← firstLine "git" #["status", "--porcelain", "--", ".", ":!results"]
  return Json.mkObj [
    ("date", ← firstLine "date" #["-u", "+%Y-%m-%dT%H:%MZ"]),
    ("device", Json.mkObj [
      ("selected", Json.arr ((info.splitOn "\n").toArray.map Json.str)),
      ("available", Json.arr (devices.map Json.str)),
      -- `deviceInfo` has no driver version (`CL_DRIVER_VERSION`); for an NVIDIA device this is it
      ("nvidia_driver", ← firstLine "nvidia-smi" #["--query-gpu=driver_version", "--format=csv,noheader"]),
      ("NUMLEAN_OPENCL_DEVICE", ← env "NUMLEAN_OPENCL_DEVICE"),
      ("NUMLEAN_OPENCL_FMA", ← env "NUMLEAN_OPENCL_FMA"),
      ("NUMLEAN_OPENCL_SCALAR_FN", ← env "NUMLEAN_OPENCL_SCALAR_FN")]),
    ("host", Json.mkObj [
      ("system", ← firstLine "uname" #["-srm"]),
      ("cpu", ← cpuModel),
      ("cpu_features", Json.arr ((← cpuFeatures).toArray.map Json.str)),
      -- `exp`, `log`, `sin`, `cos` of a kernel and of the semantics are the C library's
      ("c_library", ← firstLine "getconf" #["GNU_LIBC_VERSION"]),
      ("c_library_ldd", ← firstLine "ldd" #["--version"])]),
    ("build", Json.mkObj [
      ("lean", Lean.versionString),
      -- the C of every module, kernels included, is compiled by `leanc` (the toolchain's clang) unless
      -- `LEAN_CC` is set
      ("leanc", ← firstLine "leanc" #["--version"]),
      ("LEAN_CC", ← env "LEAN_CC"),
      ("flags", compileFlags),
      -- whether the JIT compiles in this process, and for which CPU
      ("jit", if NumLeanNativeFalse.jitWorks () then s!"compiles, target \"{NumLean.KernelLang.Host.Jit.theTarget ()}\"" else "does not compile"),
      -- the JIT: its compiler when it is not the one NumLean finds, its target, the threads of a launch
      ("NUMLEAN_JIT", ← env "NUMLEAN_JIT"),
      ("NUMLEAN_CC", ← env "NUMLEAN_CC"),
      ("NUMLEAN_JIT_TARGET", ← env "NUMLEAN_JIT_TARGET"),
      ("NUMLEAN_THREADS", ← env "NUMLEAN_THREADS"),
      ("NUMLEAN_TUNING", ← env "NUMLEAN_TUNING"),
      ("NUMLEAN_TUNING_HOST", ← env "NUMLEAN_TUNING_HOST"),
      ("NumLeanNativeFalse", ← firstLine "git" #["rev-parse", "HEAD"]),
      -- `false`: the program that ran is older than the sources of the commit
      ("runner_up_to_date", match ← programUpToDate "nativefalse" with | some b => Json.bool b | none => "Lake was not asked"),
      ("NumLeanNativeFalse_modified", Json.bool !dirty.isEmpty),
      ("packages", Json.mkObj (← packageRevs))])]

/-- The platform, the device and the OpenCL version of `deviceInfo`, on one line. -/
def deviceLine (info : String) : String :=
  let field (k : String) : String :=
    match (info.splitOn "\n").find? (·.startsWith (k ++ ":")) with
    | some l => (l.drop (k.length + 1)).trimAscii.toString
    | none => ""
  s!"{field "platform"} {field "device"} {field "version"}"

/-- The name of a result file: the CPU and the C library, and the OpenCL device when there is one. -/
def machineLine : IO String := do
  let host := s!"{← cpuModel} {← firstLine "getconf" #["GNU_LIBC_VERSION"]}"
  if ← hasDevice then return s!"{host} {deviceLine (← deviceInfo)}" else return host

/-- A file name: a description, lower case, with `-` for what is not a letter or digit. -/
def slug (s : String) : String :=
  let cs := s.toList.map fun c => if c.isAlphanum then c.toLower else '-'
  let rec squeeze : List Char → List Char
    | '-' :: '-' :: rest => squeeze ('-' :: rest)
    | c :: rest => c :: squeeze rest
    | [] => []
  let trimmed := ((squeeze cs).dropWhile (· == '-')).reverse.dropWhile (· == '-')
  String.ofList trimmed.reverse

end NumLeanNativeFalse.Report
