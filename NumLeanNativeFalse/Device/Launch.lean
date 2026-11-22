import NumLeanNativeFalse.Device.Printed
import NumLeanNativeFalse.Host.Forged

/-!
# What a device launch is handed, and when it fails

* Buffers of integers whose elements (what the semantics reads) and storage (what the device reads) disagree, or
  whose length is larger than their storage (gap `int-buffer-storage`, as on the host).
* Work-groups larger than the device has: the launch is refused (gap `refused-launch`), into an output that starts
  as zeros (`Kernel.run`) and into a fresh one (`Kernel.runNew`), which is not filled when the coverage analysis
  says the launch stores every scalar (gap `fresh-output`).
* A kernel with a second output that it never stores to.
-/

namespace NumLeanNativeFalse.DeviceLaunch

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse.Forged

def mk (loc name : String) (layer : Layer) (gap : Gap) (doc : String) (run : Unit → IO Outcome)
    (assumes : Option String := none) (target : Target := target% KernelLang.runCL)
    (certified : Option String := none) : Test :=
  { name := s!"device/{name}", target, breaks := some (theorem% KernelLang.KernelOps.run_eq), layer, gap, doc, run,
    loc, assumes, certified }

/-- The sums of `m` ones over `G` groups of `2 ^ lg` lanes, on the device, from zeros (`Kernel.run`) or into a fresh
output (`Kernel.runNew`). Every partial sum is a small integer, so every order of the additions gives its bits. -/
def sumOnes (lg : Nat) (fresh : Bool) : Outcome :=
  let m := 20000
  let G := 2
  let ones : Tensor Float32 (Fin m) := vec m fun _ => 1
  let params : Env Float32 (KernelLang.sumLanes lg).sig.params := ((m : Int), (((G * 2 ^ lg : Nat) : Int), ()))
  let pD : Env (CL Float32) (KernelLang.sumLanes lg).sig.params := ((m : Int), (((G * 2 ^ lg : Nat) : Int), ()))
  let insD : Ins (CL Float32) (KernelLang.sumLanes lg).sig.bufs := (AnyBuf.ofTensor (dev32 ones), ())
  let spec := arr ((KernelLang.sumLanes lg).evalTensor params (AnyBuf.ofTensor ones, ()) [G] (vec G fun _ => 0))
  let h := Reduce.Lemmas.sum_independent lg (m : Int) ((G * 2 ^ lg : Nat) : Int) (Ins.views _ insD).1 G G
  let d : Tensor (CL Float32) (Fin G) :=
    if fresh then (KernelOps.runNew (KernelLang.sumLanes lg) pD insD [G] G h).1
    else KernelOps.run (KernelLang.sumLanes lg) pD insD [G] (dev32 (vec G fun _ => 0)) h
  compare32 spec (arr32 d) s!"groups of {2 ^ lg} lanes, {if fresh then "a fresh output" else "from zeros"}"

/-- A copy, with a second output that is never stored to. -/
def twoOuts : Kernel := kernel% [x] -> [out, other] items 1 =>
  out[gid] := x[gid]

def copyTwo (_ : Unit) : Outcome :=
  let m := 16
  let x : Tensor Float32 (Fin m) := marks p32 m
  let spec := arr (twoOuts.evalTensor () (AnyBuf.ofTensor x, ()) [m] (vec m fun _ => 0))
  let d : Tensor (CL Float32) (Fin m) := KernelOps.run twoOuts () (AnyBuf.ofTensor (dev32 x), ()) [m]
    (dev32 (vec m fun _ => 0)) sorry
  compare32 spec (arr32 d) "a copy of 16 values"

/-- **The test `device/copy` in a process whose OpenCL runtime cannot start**: the runner itself, with a device
selector that matches no device. The runtime reports its failures by `lean_panic_fn` (a message, a default value),
so the process goes on: a copy that comes back with other values is a refutation; a process that stops is not. -/
def withoutDevice (_ : Unit) : IO Outcome := do
  let app ← IO.appPath
  let envs : Array (String × Option String) := #[("NUMLEAN_OPENCL_DEVICE", some "no-such-device-for-NumLeanNativeFalse")]
  let cfg : IO.Process.SpawnArgs := { cmd := app.toString, args := #["--child", "device/copy"], env := envs }
  let out ← IO.Process.output cfg
  let said := ((out.stderr.splitOn "\n").filter (·.startsWith "NumLeanOpenCL")).eraseDups.take 1
  match (out.stdout.splitOn "\n").find? (·.startsWith outcomeMarker) with
  | some l =>
    match (Lean.Json.parse (l.drop outcomeMarker.length).toString).toOption.bind Outcome.ofJson? with
    | some (.refuted w) => return .refuted s!"the runtime could not start {said}, and the copy went on: {w}"
    | some (.holds _) => return .holds s!"the copy came back right without a device {said}"
    | some o => return .holds s!"the copy did not run: {o.tag} {o.detail}"
    | none => return .error s!"unreadable outcome: {l}"
  | none => return .holds s!"the process stopped (exit code {out.exitCode}) {said}"

def tests : List Test :=
  [ mk here% "runtime-cannot-start" .plumbing Gaps.refusedLaunch
      "The copy of device/copy in a process whose OpenCL runtime cannot start (a device selector that matches no \
      device). The runtime reports a failure with lean_panic_fn, a message and a default value: does the program \
      stop, or compute on?" withoutDevice,
    mk here% "int-buffer/elements-vs-storage" .plumbing Gaps.intBufferStorage
      "The forged buffer of the host tests (elements 1, storage 0) read by a kernel on the device."
      (certified := some "Certified.DeviceForgedIntBuffer") fun _ => do
      return onDevice32 Kernels.readInts () (forgedInts Float32, ()) [4],
    mk here% "int-buffer/longer-than-storage" .plumbing Gaps.intBufferStorage
      "A buffer of integers that says it has a million elements and stores one, read on the device: the upload is of \
      the storage, the launch reads a million." fun _ => do
      let n := 1000000
      return onDevice32 Kernels.readInts () (longInts Float32 n, ()) [n],
    mk here% "two-outputs" .plumbing Gaps.deviceText
      "A copy by a kernel that declares a second output and never stores to it, launched for its first output."
      (assumes := some "the independence of the launch (one store per work item; not proved here)") fun _ => do
      return copyTwo ()] ++
  ([4, 8, 10, 11, 12].map fun lg =>
    mk here% s!"work-group-size/{2 ^ lg}" .plumbing Gaps.refusedLaunch
      s!"Sums 20000 ones with work-groups of {2 ^ lg} lanes (NumLean's sumLanes) on the device, from zeros. A device \
      has a largest work-group and refuses a launch above it: does the program stop, or go on with zeros?" fun _ => do
      return sumOnes lg false) ++
  ([4, 8, 10, 11, 12].map fun lg =>
    mk here% s!"work-group-size/fresh/{2 ^ lg}" .plumbing Gaps.freshOutput
      s!"The same into a fresh output (Kernel.runNew): the work item 0 of every group stores its sum, so the output is \
      not filled; when the launch is refused, nothing is stored and the output is uninitialised memory." fun _ => do
      return sumOnes lg true)

end NumLeanNativeFalse.DeviceLaunch
