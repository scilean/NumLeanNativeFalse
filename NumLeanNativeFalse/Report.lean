import NumLeanNativeFalse.Basic

/-!
# What a result file says about the machine

A result is about one combination of device, driver, compiler, C library and compile flags. `Report.environment`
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

def environment : IO Json := do
  let env (n : String) : IO Json := return Json.str ((← IO.getEnv n).getD "")
  let devices ← try NumLean.OpenCL.deviceNames catch _ => pure #[]
  let info ← try NumLean.OpenCL.deviceInfo catch e => pure s!"no OpenCL device: {e}"
  let dirty ← firstLine "git" #["status", "--porcelain", "--", ".", ":!results"]
  return Json.mkObj [
    ("date", ← firstLine "date" #["-u", "+%Y-%m-%dT%H:%MZ"]),
    ("device", Json.mkObj [
      ("selected", Json.arr ((info.splitOn "\n").toArray.map Json.str)),
      ("available", Json.arr (devices.map Json.str)),
      -- `deviceInfo` has no driver version yet (`CL_DRIVER_VERSION`); for an NVIDIA device this is it
      ("nvidia_driver", ← firstLine "nvidia-smi" #["--query-gpu=driver_version", "--format=csv,noheader"]),
      ("NUMLEAN_OPENCL_DEVICE", ← env "NUMLEAN_OPENCL_DEVICE"),
      ("NUMLEAN_OPENCL_FMA", ← env "NUMLEAN_OPENCL_FMA")]),
    ("host", Json.mkObj [
      ("system", ← firstLine "uname" #["-srm"]),
      ("cpu", ← cpuModel),
      -- the host's `exp`, `log`, `sin`, `cos` are the C library's
      ("c_library", ← firstLine "getconf" #["GNU_LIBC_VERSION"]),
      ("c_library_ldd", ← firstLine "ldd" #["--version"])]),
    ("build", Json.mkObj [
      ("lean", Lean.versionString),
      -- Lean's C output is compiled by `leanc` (the toolchain's clang) unless `LEAN_CC` is set; the native
      -- libraries of NumLean and NumLeanOpenCL by the system's `cc`
      ("leanc", ← firstLine "leanc" #["--version"]),
      ("cc", ← firstLine "cc" #["--version"]),
      ("LEAN_CC", ← env "LEAN_CC"),
      ("flags", compileFlags),
      ("NumLeanNativeFalse", ← firstLine "git" #["rev-parse", "HEAD"]),
      ("NumLeanNativeFalse_modified", Json.bool !dirty.isEmpty),
      ("packages", Json.mkObj (← packageRevs))])]

/-- The platform, the device and the OpenCL version of `deviceInfo`, on one line. -/
def deviceLine (info : String) : String :=
  let field (k : String) : String :=
    match (info.splitOn "\n").find? (·.startsWith (k ++ ":")) with
    | some l => (l.drop (k.length + 1)).trimAscii.toString
    | none => ""
  s!"{field "platform"} {field "device"} {field "version"}"

/-- A file name for the selected device: its description, lower case, with `-` for what is not a letter or digit. -/
def slug (s : String) : String :=
  let cs := s.toList.map fun c => if c.isAlphanum then c.toLower else '-'
  let rec squeeze : List Char → List Char
    | '-' :: '-' :: rest => squeeze ('-' :: rest)
    | c :: rest => c :: squeeze rest
    | [] => []
  let trimmed := ((squeeze cs).dropWhile (· == '-')).reverse.dropWhile (· == '-')
  String.ofList trimmed.reverse

end NumLeanNativeFalse.Report
