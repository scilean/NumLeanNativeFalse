import NumLeanNativeFalse.Host.InPlace
import NumLeanNativeFalse.Host.WorkGroups
import NumLeanNativeFalse.Device.Launch
import NumLeanNativeFalse.Host.LibOps
import NumLeanNativeFalse.Host.Tuning

/-!
# The library primitives, the device's functions, and the exact operations on the device

* **`LibOp` on the device** (gap `lib-op-text`): the kernels of `Host/LibOps.lean` launched on the device against
  their semantics on the device scalars (`onDeviceSem32`, `onDeviceSem64`): the unsigned operations and conversions
  at their edges, `ureal` of a `u64`, `fma` at the inputs where computing it in `double` rounds twice, `tanh` at its
  extremes (with `NUMLEAN_OPENCL_SCALAR_FN=device`, the device's on both sides), and the small arrays of integers, which only a device
  compiles.
* **The device's functions are one function** (gap `device-fn`): a kernel that calls `exp`, `log`, `sin`, `cos`,
  `tanh` of literals, which the device compiler may fold with another library than the one it runs, against
  the device's scalar functions of the same arguments (a process with `NUMLEAN_OPENCL_SCALAR_FN=device`).
* **Exact laws on the device**: `deviceCxRingOps32`, `…64` (NumLeanOpenCL's complex tensor algebra by generated
  kernels, `LawfulTensorRingOps`: the `Vector` specification bit for bit) and the ordered scatter-add of the device
  (`LawfulTensorScatterAddOps`, NumLean's kernel or the hand-written one where NumLean has none), against NumLean's
  generic loops on the host with the same values.
-/

namespace NumLeanNativeFalse.DeviceLibOps

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse.LibOps NumLeanNativeFalse.Printed

def mk (loc name : String) (layer : Layer) (gap : Gap) (doc : String) (run : Unit → IO Outcome)
    (target : Target := target% KernelLang.launchCL) (breaks : Lean.Name := theorem% KernelLang.KernelOps.launch_eq)
    (certified : Option String := none) (assumes : Option String := none) : Test :=
  { name := s!"device/{name}", target, breaks := some breaks, layer, gap, doc, run, loc, certified, assumes }

/-! ### `LibOp` -/

def u32Cases (_ : Unit) : List (String × Outcome) := Id.run do
  let x := marks p32 4
  let mut os := []
  for a in u32Edges do
    for b in u32Edges do
      os := os ++ [(s!"a={a} b={b}", onDeviceSem32 u32ops (a, (b, ())) (AnyBuf.ofTensor x, ()) [14])]
  return os

def u64Cases (_ : Unit) : List (String × Outcome) := Id.run do
  let x := marks p32 4
  let mut os := []
  for a in u64Edges do
    for b in u64Edges do
      os := os ++ [(s!"a={a} b={b}", onDeviceSem32 u64ops (a, (b, ())) (AnyBuf.ofTensor x, ()) [56])]
  return os

def convCases (_ : Unit) : List (String × Outcome) := Id.run do
  let x := marks p32 4
  let mut os := []
  for i in intEdges do
    for a in [(0 : UInt32), 1, 2147483648, 4294967295] do
      for b in [(0 : UInt64), 4294967296, 18446744073709551615] do
        os := os ++ [(s!"i={i} a={a} b={b}", onDeviceSem32 convs (i, (a, (b, ()))) (AnyBuf.ofTensor x, ()) [10])]
  for b in u64Edges do
    os := os ++ [(s!"int(u64) b={b}", onDeviceSem32 intOfU64 (b, ()) (AnyBuf.ofTensor x, ()) [3])]
  return os

def ivecCases (_ : Unit) : List (String × Outcome) := Id.run do
  let x := marks p32 4
  let mut os := []
  for a in intEdges do
    for b in [(0 : Int), -1, 46341, 3037000500, -2147483648, 2147483647, 4611686018427387904] do
      os := os ++ [(s!"a={a} b={b}", onDeviceSem32 ivecK (a, (b, ())) (AnyBuf.ofTensor x, ()) [12])]
  return os

/-! ### The device's functions of literals -/

/-- Elementary functions of literals: a device compiler may fold them when it compiles the kernel. -/
def litFns : ElemKernel .real := kernel% [x] =>
  let k := gid % 12
  let mut r : real := x[gid]
  if k == 0 then r := exp(0.7)
  if k == 1 then r := exp(-87.3)
  if k == 2 then r := log(3.3)
  if k == 3 then r := log(1.0000001)
  if k == 4 then r := sin(10.1)
  if k == 5 then r := sin(100000.0)
  if k == 6 then r := cos(1.5707963)
  if k == 7 then r := cos(33.3)
  if k == 8 then r := tanh(0.55)
  if k == 9 then r := tanh(-9.2)
  if k == 10 then r := exp(10.5) * log(7.7)
  if k == 11 then r := sin(0.3) + cos(0.3)
  return r

/-! ### Exact laws -/

/-- The probe of `Tuning.probe` with the device's exact complex tensor algebra against NumLean's generic loops on
the host. -/
def cxExact32 (_ : Unit) : Outcome :=
  let host := Tuning.probe (instTensorRingOpsOfArrayType : TensorRingOps (Buffer Complex32) Complex32) Tuning.cnum32
    Tuning.bits32c
  let dev := Tuning.probe deviceCxRingOps32 (fun i => (OpenCLType.toDevice (Tuning.cnum32 i) : CLComplex32))
    (fun z => Tuning.bits32c (OpenCLType.toHost z))
  let bad := ((host.zip dev).filter fun (a, b) => a.2 != b.2).map (·.1.1)
  if bad.isEmpty then .holds s!"{host.length} methods, bit for bit" else .refuted s!"other bits than the Vector specification: {bad}"

def cxExact64 (_ : Unit) : Outcome :=
  let host := Tuning.probe (instTensorRingOpsOfArrayType : TensorRingOps (Buffer Complex64) Complex64) Tuning.cnum64
    Tuning.bits64c
  let dev := Tuning.probe deviceCxRingOps64 (fun i => (OpenCLType.toDevice (Tuning.cnum64 i) : CLComplex64))
    (fun z => Tuning.bits64c (OpenCLType.toHost z))
  let bad := ((host.zip dev).filter fun (a, b) => a.2 != b.2).map (·.1.1)
  if bad.isEmpty then .holds s!"{host.length} methods, bit for bit" else .refuted s!"other bits than the Vector specification: {bad}"

/-- The overlapping destinations `(i, j) ↦ i + j` (NumLean has no kernel for them: the hand-written one runs). -/
def diagonals (k : Nat) : Layout (h(k).prod h(k)) h(2 * k) where
  offset := .leaf 0
  stride := .prod (.leaf (.leaf 1)) (.leaf (.leaf 1))
  inBounds := by
    intro i hi
    cases i with | prod a b =>
    cases a with | leaf a =>
    cases b with | leaf b =>
    simp at hi
    simp [HTupleMap.eval, HTuple.dot, HTuple.dotWith]
    omega

/-- The ordered scatter-add on the device (`Float32`) against NumLean's generic loop on the host. -/
def scatterExact {r : Rank} {shape : Shape r} {n m : Nat} (srcMap : Layout shape h(n)) (dstMap : Layout shape h(m))
    (what : String) : Outcome :=
  let src : Float32^[n] := Tuning.vecOf (fun i => (Tuning.num i).toFloat32) n
  let dst : Float32^[m] := Tuning.vecOf (fun i => (Tuning.num (i + 100)).toFloat32) m
  let spec := ArrayType.tensorScatterAdd (Ks := Buffer Float32) src srcMap dst dstMap
  let d : CLFloat32^[m] := TensorScatterAddOps.tensorScatterAdd (Ks := CLBuffer Float32) (dev32 src) srcMap (dev32 dst) dstMap
  compare32 (arr spec) (arr32 d) what

def scatterExact64 {r : Rank} {shape : Shape r} {n m : Nat} (srcMap : Layout shape h(n)) (dstMap : Layout shape h(m))
    (what : String) : Outcome :=
  let src : Float64^[n] := Tuning.vecOf Tuning.num n
  let dst : Float64^[m] := Tuning.vecOf (fun i => Tuning.num (i + 100)) m
  let spec := ArrayType.tensorScatterAdd (Ks := Buffer Float64) src srcMap dst dstMap
  let d : CLFloat64^[m] := TensorScatterAddOps.tensorScatterAdd (Ks := CLBuffer Float64) (dev64 src) srcMap (dev64 dst) dstMap
  compare64 (arr spec) (arr64 d) what

/-- Shared operands of the device's updates (`Alias.sharedChanged` with the device instances). -/
def sharedDevice (fp64 : Bool) : Outcome :=
  let f32 (i : Nat) : CLFloat32 := OpenCLType.toDevice (Tuning.num i).toFloat32
  let c32 (i : Nat) : CLComplex32 := OpenCLType.toDevice (Tuning.cnum32 i)
  let b32 (x : CLFloat32) : UInt64 := (OpenCLType.toHost x : Float32).toBits.toUInt64
  let bc32 (z : CLComplex32) : UInt64 := Tuning.bits32c (OpenCLType.toHost z)
  let bad := (Alias.sharedChanged (inferInstance : TensorRingOps (CLBuffer Float32) CLFloat32) f32 b32).map ("CL Float32 " ++ ·) ++
    (Alias.sharedChanged (inferInstance : TensorRingOps (CLBuffer Complex32) CLComplex32) c32 bc32).map ("CL Complex32 " ++ ·) ++
    (if fp64 then
      (Alias.sharedChanged (inferInstance : TensorRingOps (CLBuffer Float64) CLFloat64)
        (fun i => OpenCLType.toDevice (Tuning.num i)) (fun x => (OpenCLType.toHost x : Float).toBits)).map ("CL Float64 " ++ ·)
     else [])
  if bad.isEmpty then .holds "axpy, scal, mul, gemv on the device: every shared operand kept its values"
  else .refuted s!"an operand still in use changed: {bad}"

/-- The maps of `Host/InPlace.lean` on the device: one launch that stores into the buffer of `x`. -/
def mapsInPlace (_ : Unit) : IO Outcome := do
  let mut out : List String := []
  for n in [1, 1000, 30000] do
    let x := InPlace.small32 n
    let d : (CL Complex32)^[n] := Tensor.ofHost x
    let swapped : (CL Complex32)^[n] := d.map fun z => RCOps.make (RCOps.im z) (RCOps.re z)
    let sums : (CL Complex32)^[n] := (Tensor.ofHost x : (CL Complex32)^[n]).map fun z => RCOps.make (RCOps.re z + 1) (RCOps.re z)
    out := out ++
      InPlace.first32 "make (im z) (re z)" x (Tensor.toHost swapped) (Tensor.ofFn fun i => RCOps.make (RCOps.im x[i]) (RCOps.re x[i])) ++
      InPlace.first32 "make (re z + 1) (re z)" x (Tensor.toHost sums) (Tensor.ofFn fun i => RCOps.make (RCOps.re x[i] + 1) (RCOps.re x[i]))
  return if out.isEmpty then .holds "2 maps of 1, 1000, 30000 entries of CL Complex32" else .refuted ("; ".intercalate (out.take 2))

/-- A step that reads the shared array it stores to, on the device, and a program within the rule. -/
def steps (_ : Unit) : Outcome :=
  cases <| [1, 3, 50].flatMap fun n =>
    let x := marks p32 (4 * n)
    let ins : Ins (CL Float32) [.real] := (AnyBuf.ofTensor (dev32 x), ())
    let insH : Ins Float32 [.real] := (AnyBuf.ofTensor x, ())
    let init := vec (4 * n) fun _ => (-1 : Float32)
    let one (what : String) (spec : Float32^[4 * n]) (got : (CL Float32)^[4 * n]) : String × Outcome :=
      (what, compare32 (arr spec) (arr32 got) s!"{n} groups")
    [one "a sum over the neighbours" (WorkGroups.neighbours.evalTensorAt () insH [n] 0 init)
        (WorkGroups.neighbours.run () ins [n] (dev32 init) (WorkGroups.neighbours_independent _ _ _)),
     one "pairs from one shared array to another" (WorkGroups.pairs.evalTensorAt () insH [n] 0 init)
        (WorkGroups.pairs.run () ins [n] (dev32 init) (WorkGroups.pairs_independent _ _ _)),
     one "s[lid] := s[(lid + 1) % 4]" (WorkGroups.rotate.evalTensorAt () insH [n] 0 init)
        (WorkGroups.rotate.run () ins [n] (dev32 init) (WorkGroups.rotate_independent _ _ _)),
     one "s[lid] := vec(s[lid][1], s[lid][0])" (WorkGroups.swapPair.evalTensorAt () insH [n] 0 init)
        (WorkGroups.swapPair.run () ins [n] (dev32 init) (WorkGroups.swapPair_independent _ _ _))]

/-- The inner tests, run with `NUMLEAN_OPENCL_SCALAR_FN=device`. -/
def hidden : List Test := [
  mk here% "inner/tanh" .plumbing Gaps.deviceFn "tanh in a kernel against tanh of the device scalars, in this process." fun _ => do
    let r := [("Float32 edges", onDeviceSem32 tanhK () (AnyBuf.ofTensor (t32 tanhEdges32), ()) [tanhEdges32.size]),
      ("Float32", onDeviceSem32 tanhK () (AnyBuf.ofTensor (floats32 1024 1), ()) [1024])]
    if ← hasFp64 then
      return cases (r ++ [("Float64 edges", onDeviceSem64 tanhK () (AnyBuf.ofTensor (t64 tanhEdges64), ()) [tanhEdges64.size])])
    else return noteFp64 (cases r),
  mk here% "inner/literals" .plumbing Gaps.deviceFn "Functions of literals in a kernel against the functions of the \
    device scalars, in this process." fun _ => do
    let n := 24
    let r := [("Float32", onDeviceSem32 litFns () (AnyBuf.ofTensor (marks p32 n), ()) [n])]
    if ← hasFp64 then return cases (r ++ [("Float64", onDeviceSem64 litFns () (AnyBuf.ofTensor (marks p64 n), ()) [n])])
    else return noteFp64 (cases r)]

def tests : List Test := [
  mk here% "in-place/shared-operand" .plumbing Gaps.deviceText
    "axpy, scal, mul and gemv (with beta) of the device instances (CL Float32, CL Complex32, CL Float64) on an operand \
    that the caller reads again: the runtime writes into a device buffer in place only when it is exclusive (Lean's \
    reference count and the holders of a reinterpreted buffer), so the operand must keep its values." fun _ => do
    return sharedDevice (← hasFp64),
  mk here% "in-place/components" .plumbing Gaps.inPlaceLaunch
    "x.map fun z => make (im z) (re z) and make (re z + 1) (re z) at CL Complex32, one launch that stores into the buffer of x, against \
    Tensor.ofFn of the same function on the host: the OpenCL stores the parts of an entry one after the other, as the C does."
    mapsInPlace,
  mk here% "work-groups" .plumbing Gaps.deviceText
    "Work-group programs with shared arrays: two whose steps read only arrays that they do not store to, and the two of \
    work-groups/step-reads-its-stores, which the device must not run as printed (Kernel.devPlan has their issues), against the semantics."
    fun _ => return steps (),
  mk here% "lib-op/u32" .plumbing Gaps.libOpText
    "The u32 operations of Host/LibOps.lean (+ - * / % bitwise, shifts by 0 to 2^32 - 1, comparisons) on the device \
    against Lean's UInt32." fun _ => do return cases (u32Cases ()),
  mk here% "lib-op/u64" .plumbing Gaps.libOpText
    "The u64 operations on the device against Lean's UInt64." fun _ => do return cases (u64Cases ()),
  mk here% "lib-op/conversions" .plumbing Gaps.libOpText
    "u32(i), u64(i), widen, narrow, int(u), literals modulo the width, on the device." fun _ => do
    return cases (convCases ()),
  mk here% "lib-op/int-vectors" .plumbing Gaps.libOpText
    "Small arrays of integers (ivec, + - *, components at computed indices, outside too) with components at the edges \
    of 32 and 64 bits, on the device (the host compiles no such kernel): the width of a launch must hold every \
    component, or the launch runs the semantics." fun _ => do
    return cases (ivecCases ()),
  mk here% "lib-op/ureal-u64" .exactCore Gaps.libOpText
    "ureal(u) of a u64 on the device at Float32, at values where (float)(double)u rounds twice." fun _ => do
    let t : Tensor UInt64 (Fin u64ToFloat.size) := Tensor.ofFn fun i => u64ToFloat[i]
    let n := u64ToFloat.size
    let r32 := onDeviceSem32 urealK () (AnyBuf.ofUInt64 t, ()) [n] "Float32"
    if ← hasFp64 then return cases [("Float32", r32), ("Float64", onDeviceSem64 urealK () (AnyBuf.ofUInt64 t, ()) [n] "Float64")]
    else return noteFp64 r32,
  mk here% "lib-op/fma" .claimed Gaps.libOpText
    "fma(a, x, y) on the device at the triples where fma in double rounded to float gives other bits than a fused \
    float operation, and on floats of every kind, against CLFloat32.fma (the host's Float32.fma, one rounding)." fun _ => do
    let n := 2048
    let a32 := t32 (fmaHard.map (·.1)).toArray
    let x32 := t32 (fmaHard.map (·.2.1)).toArray
    let y32 := t32 (fmaHard.map (·.2.2)).toArray
    let r := [("Float32, hard cases", onDeviceSem32 fmaK () (AnyBuf.ofTensor a32, AnyBuf.ofTensor x32, AnyBuf.ofTensor y32, ())
        [fmaHard.length]),
      ("Float32, every kind", onDeviceSem32 fmaK () (AnyBuf.ofTensor (floats32 n 1), AnyBuf.ofTensor (floats32 n 2),
        AnyBuf.ofTensor (floats32 n 3), ()) [n])]
    if ← hasFp64 then
      let a64 := t64 (fmaHard64.map (·.1)).toArray
      let x64 := t64 (fmaHard64.map (·.2.1)).toArray
      let y64 := t64 (fmaHard64.map (·.2.2)).toArray
      return cases (r ++ [("Float64, hard cases", onDeviceSem64 fmaK () (AnyBuf.ofTensor a64, AnyBuf.ofTensor x64,
        AnyBuf.ofTensor y64, ()) [fmaHard64.length])])
    else return noteFp64 (cases r),
  mk here% "lib-op/tanh" .plumbing Gaps.deviceFn
    "tanh(x) on the device at its extremes and on floats of every kind, against tanh of the device scalars in a \
    process with NUMLEAN_OPENCL_SCALAR_FN=device (the device's on both sides: one function; against the host's it is \
    device/tanh)." (assumes := Gaps.deviceMode) fun _ =>
    Tuning.inChild "device/inner/tanh" #[("NUMLEAN_OPENCL_SCALAR_FN", some "device")],
  mk here% "device-fn/literals" .plumbing Gaps.deviceFn
    "exp, log, sin, cos, tanh of literals in a kernel (exp(0.7), sin(1e5), tanh(-9.2), …), which the device compiler \
    may fold when it builds the kernel, against the device's scalar functions of the same arguments at run time (a \
    process with NUMLEAN_OPENCL_SCALAR_FN=device). Refuted on the NVIDIA RTX 5070 Ti before NumLeanOpenCL 5bcacd4; \
    since then an argument that reads no memory passes through a volatile local (k_opq), which the compiler does \
    not fold." (assumes := Gaps.deviceMode) fun _ =>
    Tuning.inChild "device/inner/literals" #[("NUMLEAN_OPENCL_SCALAR_FN", some "device")],
  mk here% "exact/complex-ring32" .exactCore Gaps.deviceText
    "Every method of deviceCxRingOps32 (NumLeanOpenCL's complex tensor algebra by generated kernels, whose laws are \
    LawfulTensorRingOps: the Vector specification bit for bit) on 1000 entries and 24 x 24 matrices of values of \
    magnitudes 10^-3 to 10^3, against NumLean's generic loops on the host."
    (target := trusted% KernelLang.deviceCxRingOps32 "launches of generated kernels; exact laws")
    (breaks := ``KernelLang.lawful_deviceCxRingOps32) fun _ => do
    return cxExact32 (),
  mk here% "exact/complex-ring64" .exactCore Gaps.deviceText
    "The same for deviceCxRingOps64."
    (target := trusted% KernelLang.deviceCxRingOps64 "launches of generated kernels; exact laws")
    (breaks := ``KernelLang.lawful_deviceCxRingOps64) fun _ => do
    if ← hasFp64 then return cxExact64 () else return .skipped "no fp64",
  mk here% "exact/scatter-add" .exactCore Gaps.deviceText
    "The ordered scatter-add of the device (LawfulTensorScatterAddOps: the additions into one destination in the \
    order of the indices, bit for bit) into one place from 5000 and from 50 entries (NumLean's kernel), and along \
    the overlapping diagonals (i, j) ↦ i + j of 50 x 50 and 400 x 400 entries (the hand-written kernel), with values \
    whose sums depend on the order, against NumLean's generic loop on the host."
    (target := trusted% KernelLang.scatterAddCL32 "NumLean's kernel or the hand-written one; exact laws")
    (breaks := ``KernelLang.lawfulScatterCLFloat32) fun _ => do
    let r := [("into one, 5000", scatterExact (Layout.id h(5000)) (Tuning.toSeven 5000) "5000 into 7, Float32"),
      ("into one, 50", scatterExact (Layout.id h(50)) (Tuning.toSeven 50) "50 into 7, Float32"),
      ("diagonals 50", scatterExact (Layout.rowMajor (h(50).prod h(50))) (diagonals 50) "diagonals 50 x 50, Float32"),
      ("diagonals 400", scatterExact (Layout.rowMajor (h(400).prod h(400))) (diagonals 400) "diagonals 400 x 400, Float32")]
    if ← hasFp64 then
      return cases (r ++ [("into one 64", scatterExact64 (Layout.id h(5000)) (Tuning.toSeven 5000) "5000 into 7, Float64"),
        ("diagonals 64", scatterExact64 (Layout.rowMajor (h(400).prod h(400))) (diagonals 400) "diagonals 400 x 400, Float64")])
    else return noteFp64 (cases r)]

end NumLeanNativeFalse.DeviceLibOps
