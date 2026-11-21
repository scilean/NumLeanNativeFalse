import NumLeanNativeFalse.Gen

/-!
# Target: `KernelLang.runCL32`, which is `Kernel.run` on device tensors of `CL Float32`

* **Logical body**: `k.evalTensor J params ins`, the semantics of the kernel entry by entry.
* **Run-time body** (`runCL32Impl`): the kernel is printed as OpenCL C and launched once on the device buffers;
  when no machine integer width is exact for the launch, the semantics itself runs.
* **Theorem a difference refutes**: `KernelOps.run_eq` at `CL Float32`, `k.run params ins J = k.evalTensor J params
  ins`, which holds by `rfl`.

Unless a test says otherwise it compares the device with `Kernel.run` on host tensors (`hostVsDevice`).
-/

namespace NumLeanNativeFalse.RunCL32

open KernelLang NumLean NumLeanNativeFalse.Gen

def mk (loc name : String) (layer : Layer) (gap : Gap) (doc : String) (run : IO Outcome) (assumes : Option String := none) : Test :=
  { name := s!"runCL32/{name}", target := target% KernelLang.runCL32,
    breaks := some (theorem% KernelLang.KernelOps.run_eq), layer, gap, doc, assumes, run, loc }

/-! ## Layer 0: no floating-point arithmetic -/

def copyK : Kernel .real := kernel% [x] => return x[gid]

/-! ### Integers, loops, small arrays -/

def loopHiMut : Kernel .real := kernel% (m : int) [x] =>
  let mut hi := m
  let mut c := 0
  for _k in [0:hi] do
    hi := hi - 1
    c := c + 1
  return real(c) + 100 * real(hi)

def loopLoMut : Kernel .real := kernel% (m : int) [x] =>
  let mut lo := 2
  let mut c := 0
  for k in [lo:m] do
    lo := lo + k
    c := c + k
  return real(c) + 1000 * real(lo)

def loopGather : Kernel .real := kernel% (m : int) [x] =>
  let mut j := gid
  let mut acc : real := 0
  for k in [0:m] do
    if x[j] > acc then
      acc := x[j]
    j := j * 2 - 3 * k
  return acc

def loopNest : Kernel .real := kernel% (m : int) [x] =>
  let mut j := 0
  let mut acc : real := 0
  for a in [0:m] do
    acc := acc + x[j]
    for b in [a:m] do
      j := j + b
    j := j - gid
  return acc

/-- The same expression before and after an assignment to its variable: nothing may be shared across it. -/
def cseMut : Kernel .real := kernel% (m : int) [x] =>
  let mut a := m + gid
  let b := (a * 7 + 1) * (a * 7 + 1) + (a * 7 + 1)
  a := a * 2
  let c := (a * 7 + 1) * (a * 7 + 1) + (a * 7 + 1)
  return real(b) + 3 * real(c)

def cseBranch : Kernel .real := kernel% (m : int) [x] =>
  let j := gid - m
  return select(j >= 0 && j < len(x), x[(j * 3 + 1) % len(x)] + x[(j * 3 + 1) % len(x)], x[gid])

/-- Components of a small array at computed positions, also outside it. -/
def dynVecW : Kernel .real := kernel% (j : int) [x] =>
  let mut v : real[3] := vec(0.0, 0.0, 0.0)
  v[gid + j] := 1
  v[gid % 2] := v[2 - gid % 3] + 2
  return v[0] + 4 * v[1] + 16 * v[2]

def dynVecR : Kernel .real := kernel% (j : int) [x : real[3]] =>
  let v := x[gid + j]
  return v[gid % 5 - 1] + 100 * v[j]

def vecSwap : Kernel (.vec 3) := kernel% [x : real[3]] : real[3] =>
  let mut v := x[gid]
  v := vec(v[1], v[2], v[0])
  v := vec(v[0], v[0], v[1])
  return v

def matIdx : Kernel .real := kernel% (i j : int) [x] =>
  let A : real[2, 3] := [[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]]
  return A[i + gid % 3 - 1, j - gid % 4]

/-- Quotients and remainders at the edges of the machine integers, also by `0` and `-1`. -/
def divEdge : Kernel .real := kernel% (a b : int) [x] =>
  let q := (a + gid) / (b - gid % 3)
  let r := (a + gid) % (b - gid % 3)
  return real(q % 1000) + 1000 * real(r % 1000)

def minmaxI : Kernel .real := kernel% (a b : int) [x] =>
  return real(min(a - gid, b) % 4096) + 4096 * real(max(a, b + gid) % 1024)

def bigMul : Kernel .real := kernel% (a b : int) [x] =>
  let p := (a + gid) * (b - gid)
  return real(p % 1000) + real((p / 1000) % 1000) * 1000

/-- Staging constants of any size. -/
def staged (c : Int) : Kernel .real := kernel% (a : int) [x] =>
  return real((a + ↑(c)) % 1000 + (↑(c) / 7) % 1000) + real(↑(c) % 1000)

def emptyRead : Kernel .real := kernel% [x, y] =>
  return x[gid] + 2 * y[gid] + real(len(x))

def edges : List Int := [0, 1, -1, 2147483647, -2147483648, 2147483648, 4294967296, 9223372036854775807,
  -9223372036854775808, 9223372036854775808, 3037000500, 46341]

def integers : IO Outcome := do
  let n := 200
  let x := marks n
  let xs := (v32 x, ())
  let mut os : List (String × Outcome) := []
  for m in [(-3 : Int), 0, 1, 7, 50] do
    os := os ++ [(s!"loopHiMut m={m}", ← hostVsDevice loopHiMut (m, ()) xs n),
      (s!"loopLoMut m={m}", ← hostVsDevice loopLoMut (m, ()) xs n),
      (s!"loopGather m={m}", ← hostVsDevice loopGather (m, ()) xs n),
      (s!"loopNest m={m}", ← hostVsDevice loopNest (m, ()) xs n),
      (s!"cseMut m={m}", ← hostVsDevice cseMut (m, ()) xs n),
      (s!"cseBranch m={m}", ← hostVsDevice cseBranch (m, ()) xs n)]
  for j in [(-5 : Int), -1, 0, 1, 2, 3, 100] do
    os := os ++ [(s!"dynVecW j={j}", ← hostVsDevice dynVecW (j, ()) xs n),
      (s!"dynVecR j={j}", ← hostVsDevice dynVecR (j, ()) (vec3s 50, ()) 60)]
    for i in [(-1 : Int), 0, 1, 2] do
      os := os ++ [(s!"matIdx i={i} j={j}", ← hostVsDevice matIdx (i, (j, ())) xs 24)]
  os := os ++ [("vecSwap", ← hostVsDevice vecSwap () (vec3s 50, ()) 66)]
  for a in edges do
    for b in edges do
      os := os ++ [(s!"divEdge a={a} b={b}", ← hostVsDevice divEdge (a, (b, ())) xs 7),
        (s!"minmaxI a={a} b={b}", ← hostVsDevice minmaxI (a, (b, ())) xs 7),
        (s!"bigMul a={a} b={b}", ← hostVsDevice bigMul (a, (b, ())) xs 7)]
    for c in edges do
      os := os ++ [(s!"staged c={c} a={a}", ← hostVsDevice (staged c) (a, ()) xs 3)]
  os := os ++ [("emptyRead, x empty", ← hostVsDevice emptyRead () (v32 #[], v32 x, ()) 10),
    ("emptyRead, both empty", ← hostVsDevice emptyRead () (v32 #[], v32 #[], ()) 10)]
  for n in [0, 1, 63, 64, 65, 1000] do
    os := os ++ [(s!"emptyRead n={n}", ← hostVsDevice emptyRead () (v32 x, v32 #[], ()) n)]
  return Outcome.all os

/-! ### A launch that fails

`CLBuffer.launchRaw` reports a failure with `lean_panic_fn`: a message on `stderr`, and the output buffers come
back as they were. The program goes on, with the uninitialised output of a per-element kernel. -/

/-- A copy of `x` with 62 parameters that it does not read: 66 kernel arguments, and a launch takes 64. -/
def manyParams : Kernel .real := kernel% (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54 a55 a56 a57 a58 a59 a60 a61 : int) [x] => return x[gid]

def zeros62 : Env Float32 manyParams.sig.params := ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ((0 : Int), ()))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-! ### An integer buffer whose elements and storage disagree

`AnyBuf.ints m dims get store range mem zero` has the logical elements (`get`) and the storage a device reads
(`store`) as independent fields; every proof it asks for is about `get`. -/

def gatherK : Kernel .real := kernel% [t : int, x] => return x[t[gid]]

/-- Four integers that are all `1`, provably; stored as four zeros. -/
def forged (R : Type) {Rs : Type} {Rt : {r : Tensor.Rank} → Tensor.Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] : AnyBuf R .int :=
  .ints 4 [4] (fun _ => 1) (.i32 (Tensor.ofFn fun _ : Fin 4 => (0 : Int32) : Tensor Int32 (Fin 4)).data) ⟨0, 1⟩
    (fun _ => by constructor <;> decide) (by constructor <;> decide)

/-- A storage of one element under a claimed size of 1000: the device reads outside its buffer. -/
def forgedSize (R : Type) {Rs : Type} {Rt : {r : Tensor.Rank} → Tensor.Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] : AnyBuf R .int :=
  .ints 1000 [1000] (fun _ => 1) (.i32 (Tensor.ofFn fun _ : Fin 1 => (1 : Int32) : Tensor Int32 (Fin 1)).data) ⟨0, 1⟩
    (fun _ => by constructor <;> decide) (by constructor <;> decide)

/-- Both sides of `run = evalTensor` on device tensors. -/
def forgedRun (n : Nat) (t : AnyBuf (CL Float32) .int) : IO Outcome := do
  let xD : (CL Float32)^[8] := dev32 (Tensor.ofFn fun i => (marks 8 10)[i]!)
  let lhs : (CL Float32)^[n] := gatherK.run () (t, ↑xD, ()) (Fin n)
  let rhs : (CL Float32)^[n] := gatherK.evalTensor (Fin n) () (t, ↑xD, ())
  return compare32 (arr32 rhs) (arr32 lhs) "evalTensor on device tensors against run"

/-! ### Literals beyond the largest float: the model's value is `±∞` -/

def hugeSci : Kernel .real := kernel% [x] => return min(x[gid], 1e39)
def hugeNat : Kernel .real := kernel% [x] =>
  let big : real := 1000000000000000000000000000000000000000000
  return min(x[gid], big)
def negHuge : Kernel .real := kernel% [x] => return max(x[gid], -1e39)
def tiny : Kernel .real := kernel% [x] => return max(x[gid], 1e-60)

/-! ### Random kernels -/

def randomKernels (seed0 count : Nat) : IO Outcome := do
  let n := 41
  let x := marks 29 1
  let y := marks 53 1000
  let mut ran := 0
  let mut slow := 0
  for c in [0:count] do
    let seed := seed0 + c
    let k := gKernel seed.toUInt64
    let t := tbuf 37 seed
    for (p, q) in paramSets, flag in [true, false, true, false, false, true, true, false, true, false, true, false] do
      let params : Env Float32 FS.params := (p, (q, (flag, ())))
      let ins : Ins Float32 FS.bufs := (v32 x, (AnyBuf.ofInt32 t, (v32 y, ())))
      match k.launchWidth (Env.toDevice FS.params params) (insToDev32 FS.bufs ins) n [n] with
      | none => slow := slow + 1
      | some w =>
        ran := ran + 1
        if let .refuted wit ← hostVsDevice k params ins n then
          return .refuted s!"random kernel {seed} with p={p} q={q} flag={flag}: {wit}\n{k.toOpenCL .f32 w (Ins.istore FS.bufs (insToDev32 FS.bufs ins))}"
  return .holds s!"kernels {seed0} to {seed0 + count - 1}: {ran} launches compared, {slow} without a machine width (not launched)"

/-! ## Layers 1, 2 and 4: floating-point operations, one per kernel

The printed kernel against `evalTensor` on device tensors: the operation as the device compiles it in a kernel
against the operation of the device scalar. (Whether the device scalar is the host scalar is another gap:
`OpenCL/Scalar32.lean`.) -/

/-- Floats of every kind: zeros, subnormals, the ends of the range, infinities, NaN, and random bit patterns. -/
def floats (n : Nat) (salt : Nat) : Array Float32 := Array.ofFn fun (i : Fin n) =>
  let special : Array UInt32 := #[0, 0x80000000, 1, 0x80000001, 0x007fffff, 0x00800000, 0x7f7fffff, 0xff7fffff,
    0x7f800000, 0xff800000, 0x7fc00000, 0x3f800000, 0xbf800000, 0x3f000000, 0x40000000, 0x3eaaaaab, 0x40490fdb,
    0x00000100, 0x33800000, 0x4b800000, 0x7e967699, 0x0da24260]
  let h := (sub (i.val.toUInt64 * 2 + salt.toUInt64) 77)
  if i.val % 4 == 0 then Float32.ofBits (special[(h.toNat / 7) % special.size]!)
  else if i.val % 4 == 1 then
    -- a moderate value: sign, exponent near zero, random mantissa
    Float32.ofBits ((h.toUInt32 &&& (0x807fffff : UInt32)) ||| (((120 : UInt32) + (h >>> 40).toUInt32 % 16) <<< 23))
  else Float32.ofBits h.toUInt32

def addK : Kernel .real := kernel% [x, y] => return x[gid] + y[gid]
def subK : Kernel .real := kernel% [x, y] => return x[gid] - y[gid]
def mulK : Kernel .real := kernel% [x, y] => return x[gid] * y[gid]
def divK : Kernel .real := kernel% [x, y] => return x[gid] / y[gid]
def sqrtK : Kernel .real := kernel% [x, y] => return sqrt(x[gid])
def expK : Kernel .real := kernel% [x, y] => return exp(x[gid])
def logK : Kernel .real := kernel% [x, y] => return log(x[gid])
def sinK : Kernel .real := kernel% [x, y] => return sin(x[gid])
def cosK : Kernel .real := kernel% [x, y] => return cos(x[gid])
def exactK : Kernel .real := kernel% [x, y] =>
  return select(x[gid] < y[gid], min(x[gid], -y[gid]), max(abs(x[gid]), y[gid]))
/-- `a * b + c` must stay a product and a sum (no contraction into a fused multiply-add). -/
def mulAddK : Kernel .real := kernel% [x, y] => return x[gid] * y[gid] + x[gid]

/-- Both sides of `run = evalTensor` on device tensors: the printed kernel against the semantics entry by entry,
whose operations are those of the device scalar `CL Float32`. -/
def binary (k : Kernel .real) (h : k.sig = { params := [], bufs := [.real, .real] }) : IO Outcome := do
  let n := 2048
  let x : (CL Float32)^[n] := dev32 (Tensor.ofFn fun i => (floats n 1)[i]!)
  let y : (CL Float32)^[n] := dev32 (Tensor.ofFn fun i => (floats n 2)[i]!)
  let ins : Ins (CL Float32) k.sig.bufs := h ▸ ((AnyBuf.ofTensor x, AnyBuf.ofTensor y, ()) : Ins (CL Float32) [.real, .real])
  let lhs : (CL Float32)^[n] := k.run (h ▸ ()) ins (Fin n)
  let rhs : (CL Float32)^[n] := k.evalTensor (Fin n) (h ▸ ()) ins
  return compare32 (arr32 rhs) (arr32 lhs) s!"evalTensor on device tensors against run, n = {n}"

def tests (seed fuzz : Nat) : List Test :=
  let chunk := 50
  [ mk here% "copy" .plumbing Gaps.printedKernel "Copies an array on the GPU and checks that every entry arrives unchanged. The simplest possible kernel: the control for everything else." (hostVsDevice copyK () (v32 (marks 1000), ()) 1000),
    mk here% "integers" .plumbing Gaps.printedKernel
      "Runs a batch of small GPU kernels that do integer arithmetic, loops and indexing into small vectors, and checks that the GPU gives the same answers as plain Lean. Looks for mistakes in how a kernel is translated to OpenCL C."
      integers,
    mk here% "many-arguments" .plumbing Gaps.refusedLaunch
      "Runs a kernel with 62 parameters. The OpenCL layer accepts at most 64 arguments and refuses this launch. The question is whether the program stops, or carries on with whatever was in memory."
      (hostVsDevice manyParams zeros62 (v32 (marks 16), ()) 16),
    mk here% "forged-int-buffer/contents" .plumbing Gaps.intBufferStorage
      "Builds an integer index array whose logical contents (what proofs see) differ from the bytes actually stored, using only its public constructor. Lean reads one, the GPU reads the other."
      (forgedRun 4 (forged (CL Float32))),
    mk here% "forged-int-buffer/size" .plumbing Gaps.intBufferStorage
      "The same trick with a wrong length: the array claims 1000 entries and stores one, so the GPU reads past the end of its memory."
      (forgedRun 1000 (forgedSize (CL Float32))),
    mk here% "literals-beyond-float-range" .plumbing Gaps.printedKernel
      "Uses number literals too large or too small for a 32-bit float (1e39, 1e-60) inside a kernel, and checks that the GPU sees infinity or zero, as Lean does."
      (do
        let x := v32 (marks 16)
        return Outcome.all [("1e39", ← hostVsDevice hugeSci () (x, ()) 16), ("10^42", ← hostVsDevice hugeNat () (x, ()) 16),
          ("-1e39", ← hostVsDevice negHuge () (x, ()) 16), ("1e-60", ← hostVsDevice tiny () (x, ()) 16)]) ] ++
  ((List.range ((fuzz + chunk - 1) / chunk)).map fun c =>
    mk here% s!"random-kernels/{seed + c * chunk}" .plumbing Gaps.printedKernel
      s!"Generates {min chunk (fuzz - c * chunk)} random kernels (integer arithmetic, branches, loops and array reads, no floating-point arithmetic) from seed {seed + c * chunk} and checks the GPU against plain Lean for each. A fuzzer for the translation of kernels to OpenCL C."
      (randomKernels (seed + c * chunk) (min chunk (fuzz - c * chunk)))) ++
  [ mk here% "add" .exactCore Gaps.printedKernel "Computes x + y inside a compiled GPU kernel and, separately, one value at a time with the GPU's own scalar operation. Both must give identical bits: compiling an operation into a kernel must not change its result." (binary addK rfl),
    mk here% "sub" .exactCore Gaps.printedKernel "Computes x - y inside a compiled GPU kernel and, separately, one value at a time with the GPU's own scalar operation. Both must give identical bits: compiling an operation into a kernel must not change its result." (binary subK rfl),
    mk here% "mul" .exactCore Gaps.printedKernel "Computes x * y inside a compiled GPU kernel and, separately, one value at a time with the GPU's own scalar operation. Both must give identical bits: compiling an operation into a kernel must not change its result." (binary mulK rfl),
    mk here% "compare-min-max-abs-neg" .exactCore Gaps.printedKernel "Comparisons, min, max, absolute value and negation inside a kernel, on awkward inputs (zeros, infinities, NaN, the tiniest numbers), against the GPU's scalar operations." (binary exactK rfl),
    mk here% "no-contraction" .exactCore Gaps.printedKernel "Computes x * y + x in a kernel. A GPU compiler may fuse this into a single multiply-add instruction, which rounds differently; NumLean forbids that. Checks that the result is the unfused one." (binary mulAddK rfl),
    mk here% "div" .claimed Gaps.printedKernel "Computes x / y inside a compiled GPU kernel and, separately, one value at a time with the GPU's own scalar operation. Both must give identical bits: compiling an operation into a kernel must not change its result." (binary divK rfl),
    mk here% "sqrt" .claimed Gaps.printedKernel "Computes sqrt x inside a compiled GPU kernel and, separately, one value at a time with the GPU's own scalar operation. Both must give identical bits: compiling an operation into a kernel must not change its result." (binary sqrtK rfl),
    mk here% "exp" .unspecified Gaps.printedKernel "Computes exp x inside a compiled GPU kernel and, separately, one value at a time with the GPU's own scalar operation. Both must give identical bits: compiling an operation into a kernel must not change its result." (binary expK rfl),
    mk here% "log" .unspecified Gaps.printedKernel "Computes log x inside a compiled GPU kernel and, separately, one value at a time with the GPU's own scalar operation. Both must give identical bits: compiling an operation into a kernel must not change its result." (binary logK rfl),
    mk here% "sin" .unspecified Gaps.printedKernel "Computes sin x inside a compiled GPU kernel and, separately, one value at a time with the GPU's own scalar operation. Both must give identical bits: compiling an operation into a kernel must not change its result." (binary sinK rfl),
    mk here% "cos" .unspecified Gaps.printedKernel "Computes cos x inside a compiled GPU kernel and, separately, one value at a time with the GPU's own scalar operation. Both must give identical bits: compiling an operation into a kernel must not change its result." (binary cosK rfl) ]

end NumLeanNativeFalse.RunCL32
