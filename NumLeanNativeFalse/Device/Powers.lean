import NumLeanNativeFalse.Device.Scalar
import NumLeanNativeFalse.Host.Powers

/-!
# Powers on the device, and the choice of a platform

* `device/powers/kernel`: `x[gid] ^ n` in a launched kernel: products for `n ≤ 3` (the same bits as on the host), the
  built-in `pow` of OpenCL above (`device/powers/kernel-pow`, a trusted function that is not the host's);
* `device/powers/maps`: `v ^ 2`, `v ^ 3` in `Tensor.map`, `Tensor.cmap` on device tensors (the hand-written kernels,
  `k_sq`, `k_cube`);
* `CLFloat32/powers`, `CLComplex32/powers`: powers of scalars that are on the device (the kernel `scalar_cpow`) against the
  host's, for `Nat` and `Int` exponents, with the laws `npow_two`, `npow_three` and `‖x‖₂²`;
* `CLComplex32/powers/large-exponent`: exponents that are no machine integer for the Lean runtime;
* `platform/select`: `Platform.select` at the scalars of both libraries.
-/

namespace NumLeanNativeFalse.DevicePowers

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse.Powers NumLeanNativeFalse.Printed

def n : Nat := 1024

def kernelOf (e : Nat) : Outcome :=
  onDevice32 (powK e) () (AnyBuf.ofTensor (bases32 n), AnyBuf.ofTensor (bases32 n), ()) [n] s!"x ^ {e}, Float32"

/-- Data on the device: the real numbers, and the pairs of them. -/
def zs : Complex32^[n] :=
  let y := bases32 n
  Tensor.ofFn fun i => ⟨y[i], y.data.getD ((i.val * 31 + 7) % n) 0⟩

def sq {m : Nat} (x : (CL Float32)^[m]) : (CL Float32)^[m] := x.map fun v => v ^ 2
def cube {m : Nat} (x : (CL Float32)^[m]) : (CL Float32)^[m] := x.map fun v => v ^ 3
def mixed {m : Nat} (x : (CL Float32)^[m]) : (CL Float32)^[m] := x.map fun v => v ^ 0 + v ^ 1 * v ^ 2 - (v - v ^ 3) ^ 2
def csq {m : Nat} (x : (CL Complex32)^[m]) : (CL Complex32)^[m] :=
  x.cmap fun z => RCOps.make (RCOps.re z ^ 2 + RCOps.im z ^ 3) (RCOps.im z ^ 2)

def arrC {m : Nat} (x : (CL Complex32)^[m]) : Array Float32 :=
  (arr (Tensor.toHost x : Complex32^[m])).flatMap fun z => #[z.re, z.im]

def maps (_ : Unit) : IO Outcome := do
  let x ← hide (bases32 n)
  let xd := dev32 x
  let z ← hide zs
  let zd : (CL Complex32)^[n] := Tensor.ofHost z
  return cases [
    ("v ^ 2", compare32 ((arr x).map fun v => v ^ 2) (arr32 (sq xd)) "Float32"),
    ("v ^ 3", compare32 ((arr x).map fun v => v ^ 3) (arr32 (cube xd)) "Float32"),
    ("v ^ 0 + v ^ 1 * v ^ 2 - (v - v ^ 3) ^ 2", compare32 ((arr x).map fun v => v ^ 0 + v ^ 1 * v ^ 2 - (v - v ^ 3) ^ 2) (arr32 (mixed xd)) "Float32"),
    ("the real parts of a complex map", compare32 ((arr z).flatMap fun z => #[z.re ^ 2 + z.im ^ 3, z.im ^ 2]) (arrC (csq zd)) "Complex32")]

/-! ### Scalars on the device -/

def count : Nat := 256

def realPowers (_ : Unit) : IO Outcome := do
  let x ← hide (bases32 count)
  let xd := dev32 x
  let mut os : List (String × Outcome) := []
  let go (what : String) (f : CLFloat32 → CLFloat32) (g : Float32 → Float32) : String × Outcome :=
    (what, compare32 ((arr x).map g) (Array.ofFn fun (i : Fin count) => (OpenCLType.toHost (f xd[i]) : Float32)) s!"{count} operands")
  for e in [0, 1, 2, 3, 4, 7, 100] do
    let k ← hide e
    os := os ++ [go s!"x ^ {e}" (· ^ k) (· ^ k)]
  for e in [(-3 : Int), -1, 0, 1, 2, 3, 5] do
    let k ← hide e
    os := os ++ [go s!"x ^ ({e} : Int)" (· ^ k) (· ^ k)]
  return cases (os ++ [go "x ^ 2 = x * x" (· ^ 2) (fun a => a * a), go "x ^ 3 = x * x * x" (· ^ 3) (fun a => a * a * a),
    go "‖x‖₂²" (fun a => ‖a‖₂²) (fun a => ‖a‖₂²)])

/-- `f` of every entry of `z` on the device, read back, against `g` on the host. -/
def goC (z : Complex32^[count]) (zd : (CL Complex32)^[count]) (what : String) (f : CLComplex32 → CLComplex32)
    (g : Complex32 → Complex32) : String × Outcome :=
  let two (a : Array Complex32) : Array Float32 := a.flatMap fun w => #[w.re, w.im]
  (what, compare32 (two ((arr z).map g)) (two (Array.ofFn fun (i : Fin count) => (OpenCLType.toHost (f zd[i]) : Complex32)))
    s!"{count} operands")

def zc : Complex32^[count] :=
  let y := bases32 count
  Tensor.ofFn fun i => ⟨y[i], y.data.getD ((i.val * 31 + 7) % count) 0⟩

def complexPowers (_ : Unit) : IO Outcome := do
  let z ← hide zc
  let zd : (CL Complex32)^[count] := Tensor.ofHost z
  let mut os : List (String × Outcome) := []
  for e in [0, 1, 2, 3, 4, 5, 8, 13, 100, 2 ^ 40 + 1] do
    let k ← hide e
    os := os ++ [goC z zd s!"z ^ {e}" (· ^ k) (· ^ k)]
  for e in [(0 : Int), 1, 2, 3, 6] do
    let k ← hide e
    os := os ++ [goC z zd s!"z ^ ({e} : Int)" (· ^ k) (· ^ k)]
  return cases (os ++ [goC z zd "z ^ 2 = z * z" (· ^ 2) (fun a => a * a), goC z zd "z ^ 3 = z * z * z" (· ^ 3) (fun a => a * a * a)])

def complexInverse (_ : Unit) : IO Outcome := do
  let z ← hide zc
  let zd : (CL Complex32)^[count] := Tensor.ofHost z
  let mut os : List (String × Outcome) := []
  for e in [(-1 : Int), -2, -3, -5] do
    let k ← hide e
    os := os ++ [goC z zd s!"z ^ ({e})" (· ^ k) (· ^ k)]
  return cases os

/-- Powers of `i` and `1`, exact at every step, with exponents that the Lean runtime keeps as big numbers: an `Int` from `2 ^ 31`
on, a `Nat` from `2 ^ 63` on. -/
def largeExponent (kind : String) (_ : Unit) : IO Outcome := do
  let z : Complex32^[2] := Tensor.ofFn fun i => if i.val == 0 then ⟨0, 1⟩ else ⟨1, 0⟩
  let zd : (CL Complex32)^[2] := Tensor.ofHost z
  let showC (w : Complex32) : String := s!"({w.re}, {w.im})"
  let one (what : String) (host dev : Complex32) : String × Outcome :=
    (what, if host.re.toBits == dev.re.toBits && host.im.toBits == dev.im.toBits then .holds (showC host)
      else .refuted s!"the host gives {showC host}, the device {showC dev}")
  match kind with
  | "int" =>
    let e : Int ← hide (2 ^ 31 + 1)
    return cases [one "i ^ (2^31 + 1 : Int)" (z[(0 : Fin 2)] ^ e) (OpenCLType.toHost (zd[(0 : Fin 2)] ^ e))]
  | _ =>
    let e : Nat ← hide (2 ^ 63 + 1)
    return cases [one "i ^ (2^63 + 1)" (z[(0 : Fin 2)] ^ e) (OpenCLType.toHost (zd[(0 : Fin 2)] ^ e))]

/-- A process that computes the power: the host's value, or a stop with NumLeanOpenCL's message. -/
def largeOrStops (kind : String) (_ : Unit) : IO Outcome := do
  let out ← IO.Process.output { cmd := (← IO.appPath).toString, args := #["--child", s!"device/inner/large-{kind}"] }
  if (out.stderr.splitOn "the exponent is not a scalar").length > 1 && out.exitCode != 0 then
    return .holds s!"the process stops (exit code {out.exitCode}): the exponent is not a scalar"
  match (out.stdout.splitOn "\n").find? (·.startsWith outcomeMarker) with
  | some l => return ((Lean.Json.parse (l.drop outcomeMarker.length).toString).toOption.bind Outcome.ofJson?).getD (.error l)
  | none => return .error s!"no outcome (exit code {out.exitCode}); {out.stderr.take 300}"

/-! ### The platform -/

/-- Code generic in the scalar that asks where it runs. -/
@[noinline] def whereIs (R : Type) [HasPlatform R] : String := Platform.select R (cpu := "cpu") (gpu := "gpu")

/-- The branch that is not taken must not run. -/
@[noinline] def lazyIs (R : Type) [HasPlatform R] (bad : Unit → Nat) : Nat := Platform.select R (cpu := 1) (gpu := bad ())

/-- What the branch that must not run says on the standard error. -/
def ranMark : String := "NumLeanNativeFalse: the branch of the device ran"

/-- `lazyIs` on the host or on the device, in this process, with a branch for the device that says that it runs. -/
def selectInner (device : Bool) (_ : Unit) : IO Outcome := do
  let bad : Unit → Nat := fun _ => dbgTrace ranMark fun _ => 7
  let l ← hide (if device then lazyIs CLFloat32 bad else lazyIs Float32 bad)
  return .holds s!"value {l}"

/-- Which scalar runs where, and the branch of the device: at the device scalar it must run (the control: a run is seen), at the host
scalar it must not. -/
def platform (_ : Unit) : IO Outcome := do
  let got := [whereIs Float, whereIs Float32, whereIs CLFloat32, whereIs CLFloat64]
  if got != ["cpu", "cpu", "gpu", "gpu"] then return .refuted s!"Float64, Float32, CLFloat32, CLFloat64: {got}"
  let ask (which : String) : IO (Bool × Bool) := do
    let out ← IO.Process.output { cmd := (← IO.appPath).toString, args := #["--child", s!"device/inner/select-{which}"] }
    return (decide ((out.stderr.splitOn ranMark).length > 1), decide ((out.stdout.splitOn (if which == "host" then "value 1" else "value 7")).length > 1))
  let device ← ask "device"
  let host ← ask "host"
  if device != (true, true) then return .error s!"the control: the branch of the device ran, its value arrived: {device}"
  return if host == (false, true) then
      .holds s!"Float64, Float32, CLFloat32, CLFloat64: {got}; the branch of the device runs at CLFloat32 and not at Float32"
    else .refuted s!"at Float32 the branch of the device ran: {host.1}; the value is the host's: {host.2}"

def mk (loc name : String) (layer : Layer) (gap : Gap) (target : Target) (breaks : Option Lean.Name) (doc : String)
    (run : Unit → IO Outcome) : Test := { name, target, breaks, layer, gap, doc, run, loc }

def hidden : List Test := (["int", "nat"].map fun k =>
  mk here% s!"device/inner/large-{k}" .plumbing Gaps.deviceScalar (target% NumLean.CLComplex32.npow) none
    "A power with a big exponent in this process." (largeExponent k)) ++
  ([false, true].map fun d =>
    mk here% s!"device/inner/select-{if d then "device" else "host"}" .plumbing Gaps.deviceScalar
      (trusted% NumLean.Platform.select "a match on a field of the model, no trusted code") none
      "Platform.select with a branch that says that it runs, in this process." (selectInner d))

def tests : List Test := [
  mk here% "device/powers/kernel" .exactCore Gaps.deviceText (target% KernelLang.launchCL) (some ``KernelLang.KernelOps.launch_eq)
    "x[gid] ^ n for n = 0, 1, 2, 3 in a kernel launched on the device, on 1024 floats of every kind, against the semantics: \
    products, the same bits as on the host." fun _ => return cases ([0, 1, 2, 3].map fun e => (s!"n = {e}", kernelOf e)),
  mk here% "device/powers/kernel-pow" .plumbing Gaps.deviceFn (target% KernelLang.launchCL) (some ``KernelLang.KernelOps.launch_eq)
    "x[gid] ^ n for n = 4, 5, 7, 2^24 + 1 in a kernel on the device (the built-in pow of OpenCL) against the semantics (powf \
    of the host)." fun _ => return cases ([4, 5, 7, 2 ^ 24 + 1].map fun e => (s!"n = {e}", kernelOf e)),
  mk here% "device/powers/maps" .exactCore Gaps.deviceText (trusted% CLKernel.exprC "prints the tree of a map for the device") none
    "v ^ 2, v ^ 3 and a sum of small powers in Tensor.map, and powers of the real parts in Tensor.cmap, on device tensors, \
    against the same function of the host scalars." maps,
  mk here% "CLFloat32/powers" .exactCore Gaps.deviceScalar (target% NumLean.CLFloat32.pow) (some ``CLFloat32.toHost_npow)
    "x ^ n for Nat and Int exponents and ‖x‖₂² of device scalars (elements of a device tensor) against the host's, and the laws \
    x ^ 2 = x * x, x ^ 3 = x * x * x, bit for bit." realPowers,
  mk here% "CLComplex32/powers" .exactCore Gaps.deviceScalar (target% NumLean.CLComplex32.npow) (some ``CLComplex32.toHost_npow)
    "z ^ n of complex scalars on the device (the kernel scalar_cpow) for n from 0 to 2^40 + 1, Nat and Int, against the host's, \
    with signed zeros, infinities and NaNs in both parts, and the laws z ^ 2 = z * z, z ^ 3 = z * z * z." complexPowers,
  mk here% "CLComplex32/powers/negative" .claimed Gaps.deviceScalar (target% NumLean.CLComplex32.zpow) (some ``CLComplex32.toHost_zpow)
    "z ^ (-n) of complex scalars on the device against the host's: the inverse divides." complexInverse,
  mk here% "CLComplex32/powers/large-int" .plumbing Gaps.deviceScalar (target% NumLean.CLComplex32.zpow) (some ``CLComplex32.toHost_zpow)
    "i ^ (2^31 + 1 : Int) of a complex scalar on the device, against the host's i: the Lean runtime keeps an Int from 2^31 on as a \
    big number. The host's value, or a stop of the process." (largeOrStops "int"),
  mk here% "CLComplex32/powers/large-nat" .plumbing Gaps.deviceScalar (target% NumLean.CLComplex32.npow) (some ``CLComplex32.toHost_npow)
    "i ^ (2^63 + 1) of a complex scalar on the device, the same." (largeOrStops "nat"),
  mk here% "platform/select" .plumbing Gaps.deviceScalar (trusted% NumLean.Platform.select "a match on a field of the model, no trusted code") none
    "Platform.select at Float64, Float32 (cpu), CLFloat32, CLFloat64 (gpu) in code generic in the scalar, and \
    that the branch of the device does not run at Float32: it writes to the standard error of a process of its own (the control: at \
    CLFloat32 it does)." platform]

end NumLeanNativeFalse.DevicePowers
