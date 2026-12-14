import NumLeanNativeFalse.Device.Gaps
import NumLeanNativeFalse.Host.Printed
import NumLeanNativeFalse.Host.Integers
import NumLeanNativeFalse.Host.Tuning

/-!
# The printed OpenCL against the semantics

The kernels of `Host/Printed.lean` and `Host/Integers.lean`, and random kernels (`Gen.lean`), launched on the
selected OpenCL device through NumLeanOpenCL's `KernelOps (CL Float32)` and `KernelOps (CL Float64)`, against the
semantics on host tensors (`onDevice32`, `onDevice64`). The theorem a difference refutes is `KernelOps.run_eq`
at `CL K`, which holds by `rfl`.

On a device a kernel is printed and built when it is launched, so random kernels are made when the tests run
(not when the package is built, as for the host backend).
-/

namespace NumLeanNativeFalse.DevicePrinted

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse.Gen NumLeanNativeFalse.Printed

def mk (loc name : String) (layer : Layer) (gap : Gap) (doc : String) (run : Unit → IO Outcome)
    (certified : Option String := none) (assumes : Option String := none) : Test :=
  { name := s!"device/{name}", target := target% KernelLang.launchCL,
    breaks := some (theorem% KernelLang.KernelOps.launch_eq), layer, gap, doc, run, loc, certified, assumes }

/-- Two kernels whose integers have no bound (the host attribute refuses them): on a device they run the
semantics on device tensors. -/
def loopGather : ElemKernel .real := kernel% (m : int) [x] =>
  let mut j := gid
  let mut acc : real := 0
  for k in [0:m] do
    if x[j] > acc then
      acc := x[j]
    j := j * 2 - 3 * k
  return acc

def loopNest : ElemKernel .real := kernel% (m : int) [x] =>
  let mut j := 0
  let mut acc : real := 0
  for a in [0:m] do
    acc := acc + x[j]
    for b in [a:m] do
      j := j + b
    j := j - gid
  return acc

def integers (_ : Unit) : List (String × Outcome) := Id.run do
  let n := 200
  let xs : Ins Float32 [.real] := (AnyBuf.ofTensor (marks p32 n), ())
  let mut os : List (String × Outcome) := []
  let one (name : String) (m : Int) (k : ElemKernel .real) (hp : k.sig.params = [.int]) (hb : k.sig.bufs = [.real]) :
      String × Outcome :=
    (s!"{name} m={m}", onDevice32 k (hp ▸ ((m, ()) : Env Float32 [.int])) (hb ▸ xs) [n])
  for m in [(-3 : Int), 0, 1, 7, 50] do
    os := os ++ [one "loopHiMut" m loopHiMut rfl rfl, one "loopLoMut" m loopLoMut rfl rfl,
      one "loopGather" m loopGather rfl rfl, one "loopNest" m loopNest rfl rfl, one "cseMut" m cseMut rfl rfl,
      one "cseBranch" m cseBranch rfl rfl]
  let v3 : Tensor (SmallTensor Float32 h(3)) (Fin 50) :=
    Tensor.ofFn fun i => SmallTensor.ofFlat fun c => Float32.ofNat (3 * i.val + c.val + 1)
  for j in [(-5 : Int), -1, 0, 1, 2, 3, 100] do
    os := os ++ [(s!"dynVecW j={j}", onDevice32 dynVecW (j, ()) xs [n]),
      (s!"dynVecR j={j}", onDevice32 dynVecR (j, ()) (AnyBuf.ofTensorArr v3, ()) [60])]
    for i in [(-1 : Int), 0, 1, 2] do
      os := os ++ [(s!"matIdx i={i} j={j}", onDevice32 matIdx (i, (j, ())) xs [24])]
  for a in edges do
    for b in edges do
      os := os ++ [(s!"divEdge a={a} b={b}", onDevice32 divEdge (a, (b, ())) xs [7]),
        (s!"minmaxI a={a} b={b}", onDevice32 minmaxI (a, (b, ())) xs [7]),
        (s!"bigMul a={a} b={b}", onDevice32 bigMul (a, (b, ())) xs [7])]
    for c in edges do
      os := os ++ [(s!"staged c={c} a={a}", onDevice32 (staged c) (a, ()) (AnyBuf.ofTensor (marks p32 3), ()) [3])]
  let e : Tensor Float32 (Fin 0) := vec 0 fun _ => 0
  os := os ++ [("emptyRead, x empty", onDevice32 emptyRead () (AnyBuf.ofTensor e, AnyBuf.ofTensor (marks p32 n), ()) [10]),
    ("emptyRead, both empty", onDevice32 emptyRead () (AnyBuf.ofTensor e, AnyBuf.ofTensor e, ()) [10])]
  for m in [0, 1, 63, 64, 65, 1000] do
    os := os ++ [(s!"emptyRead n={m}", onDevice32 emptyRead () (AnyBuf.ofTensor (marks p32 n), AnyBuf.ofTensor e, ()) [m])]
  return os

/-- The edge sweeps of `Host/Integers.lean` on the device. -/
def sweep (k : ElemKernel .real) (h : k.sig.params = [.int, .int]) (ins : Ins Float32 k.sig.bufs) (n : Nat) :
    Outcome := Id.run do
  for a in Integers.edges do
    for b in Integers.edges do
      let params : Env Float32 k.sig.params := h ▸ ((a, (b, ())) : Env Float32 [.int, .int])
      match onDevice32 k params ins [n] with
      | .refuted w => return .refuted s!"a = {a}, b = {b}: {w}"
      | _ => pure ()
  return .holds s!"{Integers.edges.length ^ 2} launches"

def sweeps (_ : Unit) : List (String × Outcome) :=
  let x : AnyBuf Float32 .real := AnyBuf.ofTensor (marks p32 64)
  let xs : Ins Float32 [.real] := (x, ())
  [("product", sweep Integers.mulK rfl xs 3), ("difference-negation", sweep Integers.subNegK rfl xs 3),
   ("quotient-remainder", sweep Integers.divModK rfl xs 3), ("min-max-compare", sweep Integers.minMaxK rfl xs 3),
   ("loop-bounds", sweep Integers.loopK rfl xs 3), ("index-round-trip", sweep Integers.indexK rfl xs 5),
   ("integer-to-real", sweep Integers.toRealK rfl xs 6), ("unsigned-conversions", sweep Integers.unsignedK rfl xs 6),
   ("unsigned-to-integer", sweep Integers.intOfK rfl xs 4), ("unsigned-to-real", sweep Integers.urealK rfl xs 4),
   ("buffer-of-int32", sweep Integers.bufK rfl ((AnyBuf.ofInt32 Integers.ends32, x, ()) : Ins Float32 [.int, .real]) 8),
   ("buffer-of-int64", sweep Integers.bufK rfl ((AnyBuf.ofInt64 Integers.ends64, x, ()) : Ins Float32 [.int, .real]) 8)]

/-- Random kernels from `seed`, `count` of them, each over twelve pairs of parameters. -/
def randomKernels (seed count : Nat) : IO Outcome := do
  let n := 41
  let x : Tensor Float32 (Fin 29) := marks p32 29 1
  let y : Tensor Float32 (Fin 53) := marks p32 53 1000
  let mut ran := 0
  for c in [0:count] do
    let s := seed + c
    let k := gKernel s.toUInt64
    let t := tbuf 37 s
    for (p, q) in paramSets, flag in [true, false, true, false, false, true, true, false, true, false, true, false] do
      let params : Env Float32 FS.params := (p, (q, (flag, ())))
      let ins : Ins Float32 FS.bufs := (AnyBuf.ofTensor x, (AnyBuf.ofInt32 t, (AnyBuf.ofTensor y, ())))
      ran := ran + 1
      if let .refuted w := onDevice32 k params ins [n] then
        return .refuted s!"random kernel {s} with p = {p}, q = {q}, flag = {flag}: {w}"
  return .holds s!"kernels {seed} to {seed + count - 1}: {ran} launches compared"

/-- A kernel of two buffers of reals at both precisions, on floats of every kind. -/
def both (k : ElemKernel .real) (h : k.sig.bufs = [.real, .real]) (hp : k.sig.params = []) : IO Outcome := do
  let n := 4096
  let ins32 : Ins Float32 k.sig.bufs := h ▸ ((AnyBuf.ofTensor (floats32 n 1), AnyBuf.ofTensor (floats32 n 2), ()) : Ins Float32 [.real, .real])
  let ins64 : Ins Float k.sig.bufs := h ▸ ((AnyBuf.ofTensor (floats64 n 1), AnyBuf.ofTensor (floats64 n 2), ()) : Ins Float [.real, .real])
  let r32 := onDevice32 k (hp ▸ ()) ins32 [n] s!"Float32, {n} values"
  if ← hasFp64 then
    return cases [("Float32", r32), ("Float64", onDevice64 k (hp ▸ ()) ins64 [n] s!"Float64, {n} values")]
  else return noteFp64 r32

/-- A kernel of two buffers of reals at both precisions against its semantics on the device scalars. -/
def bothSem (k : ElemKernel .real) (h : k.sig.bufs = [.real, .real]) (hp : k.sig.params = []) : IO Outcome := do
  let n := 1024
  let ins32 : Ins Float32 k.sig.bufs := h ▸ ((AnyBuf.ofTensor (floats32 n 1), AnyBuf.ofTensor (floats32 n 2), ()) : Ins Float32 [.real, .real])
  let ins64 : Ins Float k.sig.bufs := h ▸ ((AnyBuf.ofTensor (floats64 n 1), AnyBuf.ofTensor (floats64 n 2), ()) : Ins Float [.real, .real])
  let r32 := onDeviceSem32 k (hp ▸ ()) ins32 [n] s!"Float32, {n} values"
  if ← hasFp64 then
    return cases [("Float32", r32), ("Float64", onDeviceSem64 k (hp ▸ ()) ins64 [n] s!"Float64, {n} values")]
  else return noteFp64 r32

/-- `tanh`, with the two buffers of the other kernels. -/
def tanhK : ElemKernel .real := kernel% [x, y] => return tanh(x[gid])

/-- The kernels that call an elementary function. -/
def fnKernels : List (String × (k : ElemKernel .real) ×' (_ : k.sig.bufs = [.real, .real]) ×' (k.sig.params = [])) :=
  [("exp", ⟨Printed.expK, rfl, rfl⟩), ("log", ⟨Printed.logK, rfl, rfl⟩), ("sin", ⟨Printed.sinK, rfl, rfl⟩),
   ("cos", ⟨Printed.cosK, rfl, rfl⟩), ("sin-cos", ⟨Printed.sinCosK, rfl, rfl⟩),
   ("tanh", ⟨tanhK, rfl, rfl⟩)]

def hidden : List Test := [
  mk here% "inner/fn-kernels" .plumbing Gaps.deviceFn "The kernels with elementary functions against their semantics at \
    the device scalars, in this process." fun _ => do
    let mut os := []
    for (name, ⟨k, h, hp⟩) in fnKernels do os := os ++ [(name, ← bothSem k h hp)]
    return cases os]

def tests : List Test := [
  mk here% "copy" .plumbing Gaps.deviceText "Copies an array on the device and checks that every entry arrives \
    unchanged: the control for everything else." fun _ => do
    return onDevice32 copyK () (AnyBuf.ofTensor (marks p32 1000), ()) [1000],
  mk here% "integers" .plumbing Gaps.deviceText "The hand-written kernels of the host tests (integers at the edges, \
    loops, sharing, small arrays, staged constants, empty buffers) and two loops whose integers have no bound, on \
    the device against the semantics." fun _ => do
    return cases (integers ()),
  mk here% "integer-sweeps" .plumbing Gaps.deviceText "The edge sweeps of the host tests (about 9000 launches: \
    products, quotients, loops, conversions, buffers of integers at the ends of 32 and 64 bits) on the device." fun _ => do
    return cases (sweeps ()),
  mk here% "literals-beyond-range" .plumbing Gaps.deviceText "Literals too large or too small for a float in a \
    kernel on the device: the model's value is infinity or zero." fun _ => do
    return onDevice32 hugeLits () (AnyBuf.ofTensor (marks p32 16), ()) [16],
  mk here% "many-arguments" .plumbing Gaps.refusedLaunch "A kernel with 62 integer parameters: more arguments than an \
    OpenCL launch takes, unless the driver packs them (packText: vectors of 16)." fun _ => do
    return onDevice32 manyParams (params62 62) (AnyBuf.ofTensor (marks p32 16), ()) [16],
  mk here% "user-primitive" .plumbing Gaps.userPrimitive "A primitive made by a user (Prim with lib := none) whose \
    meaning is 1, on the device: no backend prints it (Kernel.codegenIssues), so the launch runs the semantics. \
    Before NumLean 689934b8 the OpenCL printer printed its template, 0." fun _ => do
    return onDevice32 callFake () (AnyBuf.ofTensor (marks p32 4), ()) [4],
  mk here% "add" .exactCore Gaps.deviceText "x + y in a kernel on the device, on floats of every kind." fun _ => both Printed.addK rfl rfl,
  mk here% "sub" .exactCore Gaps.deviceText "x - y in a kernel on the device, on floats of every kind." fun _ => both Printed.subK rfl rfl,
  mk here% "mul" .exactCore Gaps.deviceText "x * y in a kernel on the device, on floats of every kind." fun _ => both Printed.mulK rfl rfl,
  mk here% "compare-min-max-abs-neg" .exactCore Gaps.deviceText "Comparisons, min, max, abs and negation in a kernel on \
    the device, on zeros of both signs, infinities, NaN and subnormals." fun _ => both Printed.exactK rfl rfl,
  mk here% "inexact-literals" .exactCore Gaps.deviceText "Literals not exact in binary in a kernel on the device." fun _ => both Printed.litK rfl rfl,
  mk here% "no-contraction" .claimed Gaps.deviceText "x * y + x in a kernel on the device: an OpenCL compiler may fuse \
    it; NumLean's text sets FP_CONTRACT OFF." fun _ => both Printed.mulAddK rfl rfl,
  mk here% "div" .claimed Gaps.deviceScalar "x / y in a kernel on the device: correctly rounded only on a device that \
    says so." fun _ => both Printed.divK rfl rfl,
  mk here% "sqrt" .claimed Gaps.deviceScalar "sqrt x in a kernel on the device." fun _ => both Printed.sqrtK rfl rfl] ++
  -- the elementary functions: the device's built-in against the host's function, which the semantics calls
  (fnKernels.map fun (name, ⟨k, h, hp⟩) =>
    mk here% name .plumbing Gaps.deviceFn s!"{name} in a kernel on the device against its semantics at the device \
      scalars, whose functions are logically the host's (CLFloat32.toHost_exp, …) and run on the host: the device's \
      built-in may give another last bit (documented by NumLeanOpenCL since rc2: scalarFnOnDevice)."
      (fun _ => bothSem k h hp) (if name == "exp" then some "Certified.DeviceFunction" else none)) ++
  [mk here% "fn-device-mode" .plumbing Gaps.deviceFn "The same kernels in a process with \
    NUMLEAN_OPENCL_SCALAR_FN=device, where the semantics calls the device's scalar kernels: one function in two \
    contexts (sin + cos may be merged into one sincos), so the bits must agree."
    (assumes := Gaps.deviceMode) fun _ =>
    Tuning.inChild "device/inner/fn-kernels" #[("NUMLEAN_OPENCL_SCALAR_FN", some "device")]] ++
((List.range 4).map fun c =>
    mk here% s!"random-kernels/{1 + 50 * c}" .plumbing Gaps.deviceText
      s!"Fifty random float-free kernels from seed {1 + 50 * c} (integer arithmetic, branches, loops, loads through a \
      buffer of integers), each over twelve pairs of parameters at the edges of the machine integers, on the device \
      against the semantics." fun _ => randomKernels (1 + 50 * c) 50)

end NumLeanNativeFalse.DevicePrinted
