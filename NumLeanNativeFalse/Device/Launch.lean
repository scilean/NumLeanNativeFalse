import NumLeanNativeFalse.Device.Printed
import NumLeanNativeFalse.Host.Forged

/-!
# What a device launch is handed, and when it fails

* Buffers of integers (gap `int-buffer-storage`): since NumLeanOpenCL `4996648` a buffer of integers is its storage
  (NumLean's `IntStore`). What a user can still write is launched and compared with the semantics: host storage
  of every kind (uploaded by the launch), device storage made by `CLBuffer.devInts32` …, a storage that no compiled
  code reads, a storage whose kind is not the one the kernel's type says, and a device buffer changed after the
  handle of a launch was made (the handle must keep its contents).
* The memo of the decisions of a launch (gap `launch-memo`): one kernel object launched on storages that differ
  in their kind only.
* Work-groups larger than the device has, from zeros (`Kernel.run`) and into a fresh output (`Kernel.runNew`),
  which is not filled when the coverage analysis says the launch stores every scalar (gap `fresh-output`).
* A runtime that cannot start (gap `refused-launch`): since `4996648` the program stops.
-/

namespace NumLeanNativeFalse.DeviceLaunch

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse.Forged

def mk (loc name : String) (layer : Layer) (gap : Gap) (doc : String) (run : Unit → IO Outcome)
    (assumes : Option String := none) (target : Target := target% KernelLang.launchCL)
    (certified : Option String := none) (breaks : Lean.Name := theorem% KernelLang.KernelOps.launch_eq) : Test :=
  { name := s!"device/{name}", target, breaks := some breaks, layer, gap, doc, run,
    loc, assumes, certified }

/-! ### Buffers of integers -/

/-- A buffer of integers at another scalar: the same storage, the same range. -/
def reint {R R' Rs Rs' : Type} {Rt : {r : Rank} → Shape r → Type} {Rt' : {r : Rank} → Shape r → Type}
    [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R]
    [SmallTensorOps R' Rt'] [HasDefaultFlatRepr R' Rs'] [ArrayType Rs' R'] : AnyBuf R .int → AnyBuf R' .int
  | .ints st d r h z => .ints st d r h z

/-- `readInts` on the device with the buffer of integers `b` over `n` positions, against the semantics on the
host with the same storage. -/
def readOnDevice (b : AnyBuf (CL Float32) .int) (n : Nat) (what : String) : Outcome :=
  let spec := arr (Kernels.readInts.toKernel.evalTensor () (reint b, ()) [n] (vec n fun _ => (0 : Float32)))
  let d : Tensor (CL Float32) (Fin (axesSize [n] * 1)) := Kernels.readInts.runFlat () (b, ()) [n]
  compare32 spec (arr32 d) what

/-- A device buffer of 32-bit integers. -/
def devI32 (xs : Array Int32) : CLBuffer Int32 := CLBuffer.ofBuffer (Buffer.ofArray xs)

/-- `readInts` launched through one kernel object, for the memo of decisions. -/
def readIntsK : Kernel := Kernels.readInts.toKernel

def readOnDeviceK (b : AnyBuf (CL Float32) .int) (n : Nat) (what : String) : Outcome :=
  let spec := arr (Kernels.readInts.toKernel.evalTensor () (reint b, ()) [n] (vec n fun _ => (0 : Float32)))
  let d : Tensor (CL Float32) (Fin (axesSize [n] * 1)) := Kernels.readInts.runFlat () (b, ()) [n] readIntsK rfl
  compare32 spec (arr32 d) what

/-- The memo of the decisions of a launch keys on the kinds of storage: one kernel object, the same size and the
same range, first a storage the device reads, then one it does not (`HostInts.elems`), then the first again. -/
def memoKinds (_ : Unit) : Outcome :=
  let n := 4096
  let host : IntStore := .host (.i32 (Buffer.ofArray (Array.ofFn fun (i : Fin n) => if i.val == 0 then (7 : Int32) else 0)))
  let elems : IntStore := .host (.elems n fun j => if j == 0 then 7 else 0)
  let u32 : IntStore := .host (.u32 (Buffer.ofArray (Array.ofFn fun (i : Fin n) => if i.val == 0 then (7 : UInt32) else 0)))
  cases [("i32", readOnDeviceK (AnyBuf.ofRanged host [n]) n "i32 storage, range [0, 7]"),
    ("elems", readOnDeviceK (AnyBuf.ofRanged elems [n]) n "elems, range [0, 7]"),
    ("u32", readOnDeviceK (AnyBuf.ofRanged u32 [n]) n "u32 storage, range [0, 7]"),
    ("i32 again", readOnDeviceK (AnyBuf.ofRanged host [n]) n "i32 storage again")]

/-- A device buffer changed after the handle of a launch was made: the handle keeps the contents it was made for
(`DevInts c`), so the launch reads `[1, 2, 3, 4]`; the changed buffer, `[4, 2, 3, 1]`. -/
def changedAfterHandle (_ : Unit) : Outcome :=
  let b := devI32 #[1, 2, 3, 4]
  let ab : AnyBuf (CL Float32) .int := AnyBuf.ofCLInt32 b [4]
  -- `swap` of an exclusive buffer is in place; `b` is held by the handle of `ab`
  let b' := if h : 0 < b.size ∧ 3 < b.size then b.swap 0 3 h.1 h.2 else b
  let ab' : AnyBuf (CL Float32) .int := AnyBuf.ofCLInt32 b' [4]
  let r1 := readOnDevice ab 4 "the handle made before the swap"
  let r2 := readOnDevice ab' 4 "the buffer after the swap"
  let want1 : Array Float32 := #[1, 2, 3, 4]
  let want2 : Array Float32 := #[4, 2, 3, 1]
  let got1 := arr32 (Kernels.readInts.runFlat () (ab, ()) [4] : Tensor (CL Float32) (Fin (axesSize [4] * 1)))
  let got2 := arr32 (Kernels.readInts.runFlat () (ab', ()) [4] : Tensor (CL Float32) (Fin (axesSize [4] * 1)))
  cases [("before", r1), ("after", r2), ("values before", compare32 want1 got1 "[1, 2, 3, 4]"),
    ("values after", compare32 want2 got2 "[4, 2, 3, 1]")]

/-! ### Work-groups, fresh outputs -/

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
    if fresh then (KernelLang.sumLanes lg).runNew pD insD [G] G h
    else (KernelLang.sumLanes lg).run pD insD [G] (dev32 (vec G fun _ => 0)) h
  compare32 spec (arr32 d) s!"groups of {2 ^ lg} lanes, {if fresh then "a fresh output" else "from zeros"}"

/-- **The test `device/copy` in a process whose OpenCL runtime cannot start**: the runner itself, with a device
selector that matches no device. Before NumLeanOpenCL `4996648` the runtime reported its failures by `lean_panic_fn`
(a message, a default value) and the copy came back with other values; now the process must stop. -/
def withoutDevice (_ : Unit) : IO Outcome := do
  let app ← IO.appPath
  let envs : Array (String × Option String) := #[("NUMLEAN_OPENCL_DEVICE", some "no-such-device-for-NumLeanNativeFalse")]
  let cfg : IO.Process.SpawnArgs := { cmd := app.toString, args := #["--child", "device/copy"], env := envs }
  let out ← IO.Process.output cfg
  let said := ((out.stderr.splitOn "\n").filter (fun l => l.startsWith "NumLeanOpenCL" || l.startsWith "INTERNAL PANIC")).eraseDups.take 1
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
      device). Before NumLeanOpenCL 4996648 the runtime reported a failure with lean_panic_fn and the copy went on \
      with other values; the process must stop." withoutDevice,
    mk here% "int-buffer/elements-vs-storage" .plumbing Gaps.intBufferStorage
      "A storage of four zeros (what is left of the forged buffer of elements 1 and storage 0, which no longer \
      elaborates), from the host and from a device buffer, read by readInts on the device." fun _ => do
      return cases [("host storage", readOnDevice (AnyBuf.ofInt32 (zerosI32 4)) 4 "host storage of zeros"),
        ("device storage", readOnDevice (AnyBuf.ofCLInt32 (devI32 #[0, 0, 0, 0]) [4]) 4 "device storage of zeros")],
    mk here% "int-buffer/longer-than-storage" .plumbing Gaps.intBufferStorage
      "One stored integer read at a million positions on the device, from a host and from a device buffer: the \
      length is the storage's, so the launch tests its bounds." fun _ => do
      let n := 1000000
      return cases [("host storage", readOnDevice (AnyBuf.ofInt32 (Tensor.ofFn fun (_ : Fin 1) => (7 : Int32))) n "one host integer"),
        ("device storage", readOnDevice (AnyBuf.ofCLInt32 (devI32 #[7]) [1]) n "one device integer"),
        ("device storage, ranged", readOnDevice (AnyBuf.ofCLInt32Ranged (devI32 #[7]) [1]) n "one device integer, ranged")],
    mk here% "int-buffer/elems" .plumbing Gaps.intBufferStorage
      "Integers that no compiled code reads (HostInts.elems) on the device: the launch must run the semantics." fun _ => do
      return readOnDevice (elemsInts (CL Float32) 1000) 1000 "1000 integers for the semantics",
    mk here% "int-buffer/storage-kinds" .plumbing Gaps.intBufferStorage
      "An int buffer whose storage is u32 (values up to 2^32 - 1), u64 (up to 2^64 - 1) or i64 (past 2^31), on the \
      host and on the device (CLBuffer.devIntsU32, devIntsU64, devInts64): the device accepts every 4-byte and 8-byte \
      storage (Ins.devStoresOK checks the width, not the sign), so the text must read the integers with their sign." fun _ => do
      let i64s : Array Int64 := #[0, -1, 2147483647, 2147483648, -2147483649, 9223372036854775807, -9223372036854775808, 5]
      let d32 : CLBuffer UInt32 := CLBuffer.ofBuffer (Buffer.ofArray u32Edges)
      let d64 : CLBuffer UInt64 := CLBuffer.ofBuffer (Buffer.ofArray u64Edges)
      let di64 : CLBuffer Int64 := CLBuffer.ofBuffer (Buffer.ofArray i64s)
      return cases [
        ("host u32", readOnDevice (unsignedAsInt (CL Float32) u32Edges) 8 "u32 host storage as int"),
        ("host u64", readOnDevice (unsigned64AsInt (CL Float32) u64Edges) 8 "u64 host storage as int"),
        ("host i64", readOnDevice (AnyBuf.ofInt64 (Tensor.ofFn fun (i : Fin 8) => i64s[i.val]!)) 8 "i64 host storage"),
        ("device u32", readOnDevice (AnyBuf.ofRanged (IntStore.ofCLU32 d32) [8]) 8 "u32 device storage as int"),
        ("device u64", readOnDevice (AnyBuf.ofRanged (IntStore.ofCLU64 d64) [8]) 8 "u64 device storage as int"),
        ("device i64", readOnDevice (AnyBuf.ofCLInt64 di64 [8]) 8 "i64 device storage"),
        ("device i64 ranged", readOnDevice (AnyBuf.ofCLInt64Ranged di64 [8]) 8 "i64 device storage, ranged")],
    mk here% "int-buffer/gather-past-storage" .plumbing Gaps.intBufferStorage
      "A gather x[idx[i]] over 64 positions on the device through one stored index (host and device storage)." fun _ => do
      let n := 64
      return cases [("host", onDevice32 Kernels.gather () (AnyBuf.ofInt32 (zerosI32 1), AnyBuf.ofTensor (marks p32 n), ()) [n]),
        ("device", Id.run do
          let x := marks p32 n
          let spec := arr (Kernels.gather.toKernel.evalTensor () (reint (AnyBuf.ofCLInt32 (devI32 #[3]) [1] : AnyBuf (CL Float32) .int), AnyBuf.ofTensor x, ())
            [n] (vec n fun _ => (0 : Float32)))
          let d : Tensor (CL Float32) (Fin (axesSize [n] * 1)) :=
            Kernels.gather.runFlat () (AnyBuf.ofCLInt32 (devI32 #[3]) [1], AnyBuf.ofTensor (dev32 x), ()) [n]
          return compare32 spec (arr32 d) "64 positions, one device index")],
    mk here% "int-buffer/changed-after-handle" .plumbing Gaps.intBufferStorage
      "A device buffer of integers swapped (CLBuffer.swap, in place when the buffer is exclusive) after the handle \
      of a launch (CLBuffer.devInts32) was made: the handle is typed by the contents it was made for, so the launch \
      must read them, not the swapped buffer." fun _ => pure (changedAfterHandle ()),
    mk here% "launch-memo/storage-kinds" .plumbing Gaps.launchMemo
      "One kernel object launched on a host i32 storage, on integers no compiled code reads (elems), on a u32 \
      storage and on the i32 storage again, all of the same size and range: the memo of the decisions of a launch \
      must tell them apart (it keys on the kinds of storage since 4996648)." fun _ => do
      return memoKinds ()] ++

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
