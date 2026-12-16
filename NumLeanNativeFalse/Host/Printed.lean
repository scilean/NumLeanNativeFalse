import NumLeanNativeFalse.Gen

/-!
# The printed C against the semantics

The C of each kernel here is printed and compiled when it is launched first (`Host.Jit.text`), or with the module that
registers it (`Registered/`, the program `nativefalse-registered`). A test launches it (`launch`, `Util.lean`) and compares
every scalar, bit for bit, with `Kernel.evalTensorAt`, the logical body of the launch; the theorem a difference refutes is
`Kernel.Lemmas.run_eq`.

Two kernels of the earlier tests, a gather along a loop and nested loops whose integers grow with the loop, are not
here: `Kernel.bound` gives them no bound, so no launch of them runs C.

* Layer 0: integers, loops, small arrays, sharing of subexpressions, literals, the arguments of a launch, and a
  primitive of the kernel language made by a user (refused since NumLean `689934b8`);
* layers 1 to 4: one real operation per kernel, on floats of every kind, at `Float32` and `Float64`. Both sides
  run on the same CPU and call the same C library, so even `exp`, `log`, `sin`, `cos` are expected to agree: a
  difference there is the C compiler's (a call it replaced, two calls it merged, a vector library), not IEEE's.
-/

namespace NumLeanNativeFalse.Printed

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse.Gen

def mk (loc name : String) (layer : Layer) (gap : Gap) (doc : String) (run : Unit → IO Outcome)
    (certified : Option String := none) : Test :=
  { name := s!"printed/{name}", target := target% KernelLang.Host.Jit.launchWith,
    breaks := some (theorem% KernelLang.Kernel.Lemmas.run_eq), layer, gap, doc, run, loc, certified }

/-! ## Layer 0: no floating-point arithmetic -/

def copyK : ElemKernel .real := kernel% [x] => return x[gid]

def loopHiMut : ElemKernel .real := kernel% (m : int) [x] =>
  let mut hi := m
  let mut c := 0
  for _k in [0:hi] do
    hi := hi - 1
    c := c + 1
  return real(c) + 100 * real(hi)

def loopLoMut : ElemKernel .real := kernel% (m : int) [x] =>
  let mut lo := 2
  let mut c := 0
  for k in [lo:m] do
    lo := lo + k
    c := c + k
  return real(c) + 1000 * real(lo)

/-- The same expression before and after an assignment to its variable: nothing may be shared across it. -/
def cseMut : ElemKernel .real := kernel% (m : int) [x] =>
  let mut a := m + gid
  let b := (a * 7 + 1) * (a * 7 + 1) + (a * 7 + 1)
  a := a * 2
  let c := (a * 7 + 1) * (a * 7 + 1) + (a * 7 + 1)
  return real(b) + 3 * real(c)

def cseBranch : ElemKernel .real := kernel% (m : int) [x] =>
  let j := gid - m
  return select(j >= 0 && j < len(x), x[(j * 3 + 1) % len(x)] + x[(j * 3 + 1) % len(x)], x[gid])

/-- Components of a small array at computed positions, also outside it. -/
def dynVecW : ElemKernel .real := kernel% (j : int) [x] =>
  let mut v : real[3] := vec(0.0, 0.0, 0.0)
  v[gid + j] := 1
  v[gid % 2] := v[2 - gid % 3] + 2
  return v[0] + 4 * v[1] + 16 * v[2]

def dynVecR : ElemKernel .real := kernel% (j : int) [x : real[3]] =>
  let v := x[gid + j]
  return v[gid % 5 - 1] + 100 * v[j]

def matIdx : ElemKernel .real := kernel% (i j : int) [x] =>
  let A : real[2, 3] := [[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]]
  return A[i + gid % 3 - 1, j - gid % 4]

/-- Quotients and remainders at the edges of the machine integers, also by `0` and `-1`. -/
def divEdge : ElemKernel .real := kernel% (a b : int) [x] =>
  let q := (a + gid) / (b - gid % 3)
  let r := (a + gid) % (b - gid % 3)
  return real(q % 1000) + 1000 * real(r % 1000)

def minmaxI : ElemKernel .real := kernel% (a b : int) [x] =>
  return real(min(a - gid, b) % 4096) + 4096 * real(max(a, b + gid) % 1024)

def bigMul : ElemKernel .real := kernel% (a b : int) [x] =>
  let p := (a + gid) * (b - gid)
  return real(p % 1000) + real((p / 1000) % 1000) * 1000

def emptyRead : ElemKernel .real := kernel% [x, y] =>
  return x[gid] + 2 * y[gid] + real(len(x))

def edges : List Int := [0, 1, -1, 2147483647, -2147483648, 2147483648, 4294967296, 9223372036854775807,
  -9223372036854775808, 9223372036854775808, 3037000500, 46341]

/-- Constants of any size, staged into the text: the member `r` of the family has the constant `edges[r]`. -/
def staged (c : Int) : ElemKernel .real := kernel% (a : int) [x] =>
  return real((a + ↑(c) ) % 1000 + (↑(c) / 7) % 1000) + real(↑(c) % 1000)

/-- The constants of the staged family: `edges` without `-2^63`, which NumLean 914bfce7 does not bound (below). -/
def stagedEdges : List Int := edges.map fun c => if c == -9223372036854775808 then -9223372036854775807 else c

def stagedF (r : Nat) : ElemKernel .real := staged (stagedEdges.getD r 0)

/-- `staged (-2^63)`: since NumLean 914bfce7 (polynomials of bounded size) the analysis gives it no bound, so
every launch of it runs the semantics. Conservative (no launch runs other C), and kept as a pin of where the analysis stops. -/
def stagedMin : ElemKernel .real := staged (-9223372036854775808)

#guard (stagedMin.toKernel.bound).isNone

/-- Literals beyond the range of the floats: the model's value is `±∞` or `0`. -/
def hugeLits : ElemKernel .real := kernel% [x] =>
  let big : real := 1000000000000000000000000000000000000000000
  return min(x[gid], 1e39) + max(x[gid], -1e39) + max(x[gid], 1e-60) + min(x[gid], big) + 1e-320 * x[gid]

/-- A copy of `x` with 62 parameters that it does not read: more words than the context of a short launch has
on the stack (`c/numlean_jit.c`). -/
def manyParams : ElemKernel .real := kernel% (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54 a55 a56 a57 a58 a59 a60 a61 : int) [x] => return x[gid] + real(a61 - a0)

/-- The 62 parameters: `a61 = 7`, the others `0`. -/
def params62 {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] : (n : Nat) → Env R (List.replicate n .int)
  | 0 => ()
  | n + 1 => ((if n == 0 then 7 else 0 : Int), params62 n)

/-! ### A primitive of the kernel language, made by a user

Before NumLean `689934b8` a primitive (`FnSpec`) carried a C template that the code generator printed verbatim, and a
primitive whose meaning is `1` and whose text is `0` proved `False`. Now a primitive has no text of its own: a
backend prints only the library's `LibOp`, a primitive claims one only with the proof that its meaning is that
operation's (`lib_spec`), `kernel_precompile` refuses a kernel that calls any other, and a launch of it runs the semantics. -/

/-- A primitive whose meaning is `1`, made by a user (`lib := none`). -/
def fakeOne : Prim [] .real where
  name := "fakeOne"
  spec := fun _ => 1

/-- It cannot claim the text of a library operation without its meaning. -/
example : True := by
  fail_if_success
    have : Prim [.real] .real := { name := "fake", spec := fun _ => 1, lib := some .tanh }
  trivial

/-- `out[i] = fakeOne()`. -/
def callFake : ElemKernel .real :=
  { sig := { params := [], bufs := [.real] }, body := .ret (.call fakeOne (fun i => i.elim0)) }

#guard callFake.toKernel.codegenIssues ==
  ["a call of the primitive `fakeOne`, which is not one of NumLean's library (`LibOp`): no backend prints it"]

/--
error: kernel_precompile: the kernel
  callFake.toKernel
has no C: a call of the primitive `fakeOne`, which is not one of NumLean's library (`LibOp`): no backend prints it
-/
#guard_msgs in
kernel_precompile callFake at Float64

/-! ## Layers 1 to 4: one real operation per kernel -/

/-- Floats of every kind: zeros, subnormals, the ends of the range, infinities, NaN, and random bit patterns. -/
def floats32 (n salt : Nat) : Tensor Float32 (Fin n) := Tensor.ofFn fun i =>
  let special : Array UInt32 := #[0, 0x80000000, 1, 0x80000001, 0x007fffff, 0x00800000, 0x7f7fffff, 0xff7fffff,
    0x7f800000, 0xff800000, 0x7fc00000, 0x3f800000, 0xbf800000, 0x3f000000, 0x40000000, 0x3eaaaaab, 0x40490fdb,
    0x00000100, 0x33800000, 0x4b800000, 0x7e967699, 0x0da24260]
  let h := sub (i.val.toUInt64 * 2 + salt.toUInt64) 77
  if i.val % 4 == 0 then Float32.ofBits (special[(h.toNat / 7) % special.size]!)
  else if i.val % 4 == 1 then
    Float32.ofBits ((h.toUInt32 &&& (0x807fffff : UInt32)) ||| (((120 : UInt32) + (h >>> 40).toUInt32 % 16) <<< 23))
  else Float32.ofBits h.toUInt32

def floats64 (n salt : Nat) : Tensor Float (Fin n) := Tensor.ofFn fun i =>
  let special : Array UInt64 := #[0, 0x8000000000000000, 1, 0x8000000000000001, 0x000fffffffffffff,
    0x0010000000000000, 0x7fefffffffffffff, 0xffefffffffffffff, 0x7ff0000000000000, 0xfff0000000000000,
    0x7ff8000000000000, 0x3ff0000000000000, 0xbff0000000000000, 0x3fe0000000000000, 0x400921fb54442d18,
    0x3fd5555555555555, 0x4330000000000000, 0x3cb0000000000000, 0x7fe1ccf385ebc8a0]
  let h := sub (i.val.toUInt64 * 2 + salt.toUInt64) 78
  if i.val % 4 == 0 then Float.ofBits (special[(h.toNat / 7) % special.size]!)
  else if i.val % 4 == 1 then
    Float.ofBits ((h &&& (0x800fffffffffffff : UInt64)) ||| (((1016 : UInt64) + (h >>> 52) % 16) <<< 52))
  else Float.ofBits h

def addK : ElemKernel .real := kernel% [x, y] => return x[gid] + y[gid]
def subK : ElemKernel .real := kernel% [x, y] => return x[gid] - y[gid]
def mulK : ElemKernel .real := kernel% [x, y] => return x[gid] * y[gid]
def divK : ElemKernel .real := kernel% [x, y] => return x[gid] / y[gid]
def sqrtK : ElemKernel .real := kernel% [x, y] => return sqrt(x[gid])
def expK : ElemKernel .real := kernel% [x, y] => return exp(x[gid])
def logK : ElemKernel .real := kernel% [x, y] => return log(x[gid])
def sinK : ElemKernel .real := kernel% [x, y] => return sin(x[gid])
def cosK : ElemKernel .real := kernel% [x, y] => return cos(x[gid])
/-- `sin` and `cos` of one argument: a C compiler may merge the two calls into one `sincos`. -/
def sinCosK : ElemKernel .real := kernel% [x, y] => return sin(x[gid]) + cos(x[gid]) * y[gid]
def exactK : ElemKernel .real := kernel% [x, y] =>
  return select(x[gid] < y[gid], min(x[gid], -y[gid]), max(abs(x[gid]), y[gid]))
/-- `a * b + c` must stay a product and a sum (no contraction into a fused multiply-add). -/
def mulAddK : ElemKernel .real := kernel% [x, y] => return x[gid] * y[gid] + x[gid]
/-- Literals that are not exact in binary, in a `Float32` kernel: printed as `double`, `x * 0.1` would be computed
in `double` and rounded twice. -/
def litK : ElemKernel .real := kernel% [x, y] =>
  return x[gid] * 0.1 + y[gid] * 1.0000001 - 0.3333333333333333 + 16777217.0 * x[gid]

/-- A kernel of two buffers of `n` reals, launched over `n`. -/
def binary {R Rs : Type} {Rt : {r : Rank} → Shape r → Type} [ROps R] [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [HasHostScalar R Rs] {n : Nat} (X : Prec R) (k : ElemKernel .real) (h : k.sig.bufs = [.real, .real])
    (hp : k.sig.params = []) (x y : Tensor R (Fin n)) : Outcome :=
  launch X k (hp ▸ ()) (h ▸ ((AnyBuf.ofTensor x, AnyBuf.ofTensor y, ()) : Ins R [.real, .real])) [n]
    (vec n fun _ => X.ofFloat 0)

def both (k : ElemKernel .real) (h : k.sig.bufs = [.real, .real]) (hp : k.sig.params = []) : IO Outcome := do
  let n := 4096
  return cases [("Float32", binary p32 k h hp (floats32 n 1) (floats32 n 2)),
    ("Float64", binary p64 k h hp (floats64 n 1) (floats64 n 2))]

/-! ## The tests -/

def integers (X : Prec R) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [ROps R] [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [HasHostScalar R Rs] : List (String × Outcome) := Id.run do
  let n := 200
  let x := marks X n
  let xs : Ins R [.real] := (AnyBuf.ofTensor x, ())
  let z (m : Nat) : Tensor R (Fin m) := vec m fun _ => X.ofFloat 0
  let mut os : List (String × Outcome) := []
  for m in [(-3 : Int), 0, 1, 7, 50] do
    os := os ++ [(s!"loopHiMut m={m}", launch X loopHiMut (m, ()) xs [n] (z n)),
      (s!"loopLoMut m={m}", launch X loopLoMut (m, ()) xs [n] (z n)),
      (s!"cseMut m={m}", launch X cseMut (m, ()) xs [n] (z n)),
      (s!"cseBranch m={m}", launch X cseBranch (m, ()) xs [n] (z n))]
  let v3 : Tensor (SmallTensor R h(3)) (Fin 50) :=
    Tensor.ofFn fun i => SmallTensor.ofFlat fun c => X.ofFloat (Float.ofNat (3 * i.val + c.val + 1))
  for j in [(-5 : Int), -1, 0, 1, 2, 3, 100] do
    os := os ++ [(s!"dynVecW j={j}", launch X dynVecW (j, ()) xs [n] (z n)),
      (s!"dynVecR j={j}", launch X dynVecR (j, ()) (AnyBuf.ofTensorArr v3, ()) [60] (z 60))]
    for i in [(-1 : Int), 0, 1, 2] do
      os := os ++ [(s!"matIdx i={i} j={j}", launch X matIdx (i, (j, ())) xs [24] (z 24))]
  for a in edges do
    for b in edges do
      os := os ++ [(s!"divEdge a={a} b={b}", launch X divEdge (a, (b, ())) xs [7] (z 7)),
        (s!"minmaxI a={a} b={b}", launch X minmaxI (a, (b, ())) xs [7] (z 7)),
        (s!"bigMul a={a} b={b}", launch X bigMul (a, (b, ())) xs [7] (z 7))]
  let e : Tensor R (Fin 0) := vec 0 fun _ => X.ofFloat 0
  os := os ++ [("emptyRead, x empty", launch X emptyRead () (AnyBuf.ofTensor e, AnyBuf.ofTensor x, ()) [10] (z 10)),
    ("emptyRead, both empty", launch X emptyRead () (AnyBuf.ofTensor e, AnyBuf.ofTensor e, ()) [10] (z 10))]
  for m in [0, 1, 63, 64, 65, 1000] do
    os := os ++ [(s!"emptyRead n={m}", launch X emptyRead () (AnyBuf.ofTensor x, AnyBuf.ofTensor e, ()) [m] (z m))]
  return os

def staged32 (_ : Unit) : List (String × Outcome) := Id.run do
  let x := marks p32 3
  let mut os := []
  for r in List.range 12 do
    for a in edges do
      os := os ++ [(s!"staged c={stagedEdges.getD r 0} a={a}", launch p32 (stagedF r) (a, ()) (AnyBuf.ofTensor x, ()) [3] (vec 3 fun _ => 0))]
  return os

def tests : List Test := [
  mk here% "copy" .plumbing Gaps.printedC
    "Copies an array through a compiled kernel and checks that every entry arrives unchanged: the control for \
    everything else." fun _ => do
    return cases [("Float32", launch p32 copyK () (AnyBuf.ofTensor (marks p32 1000), ()) [1000] (vec 1000 fun _ => 0)),
      ("Float64", launch p64 copyK () (AnyBuf.ofTensor (marks p64 1000), ()) [1000] (vec 1000 fun _ => 0))],
  mk here% "integers" .plumbing Gaps.printedC
    "Small kernels of integer arithmetic, loops, sharing of subexpressions and indexing into small arrays, at the \
    edges of the machine integers (quotients by 0 and -1, products past 2^63), against the semantics." fun _ => do
    return cases (integers p32 ++ integers p64),
  mk here% "staged-constants" .plumbing Gaps.printedC
    "Integer constants of every size written into the text of a kernel (a family, one member per constant), \
    against the semantics." fun _ => do
    return cases (staged32 ()),
  mk here% "literals-beyond-range" .plumbing Gaps.printedC
    "Literals too large or too small for a float (1e39, 10^42, 1e-60, 1e-320) inside a kernel: the model's value \
    is infinity or zero (or a subnormal at Float64)." fun _ => do
    return cases [("Float32", launch p32 hugeLits () (AnyBuf.ofTensor (marks p32 16), ()) [16] (vec 16 fun _ => 0)),
      ("Float64", launch p64 hugeLits () (AnyBuf.ofTensor (marks p64 16), ()) [16] (vec 16 fun _ => 0))],
  mk here% "many-arguments" .plumbing Gaps.printedC
    "A kernel with 62 integer parameters: its launch has more than 64 words, more than the context that a launch keeps on \
    the stack." fun _ => do
    return launch p32 manyParams (params62 62) (AnyBuf.ofTensor (marks p32 16), ()) [16] (vec 16 fun _ => 0),
  mk here% "user-primitive" .plumbing Gaps.userPrimitive
    "A primitive made by a user (Prim with lib := none) whose meaning is 1: Kernel.codegenIssues names it and \
    kernel_precompile refuses the kernel; a launch of it runs the semantics. Before NumLean 689934b8 its C text was printed verbatim."
    (rejectedAtBuild "kernel_precompile of a kernel that calls a user primitive (#guard_msgs); a primitive that \
      claims the text of tanh without its meaning (fail_if_success)"),
  mk here% "add" .exactCore Gaps.printedC "x + y in a compiled kernel, on floats of every kind, against the semantics." fun _ => both addK rfl rfl,
  mk here% "sub" .exactCore Gaps.printedC "x - y in a compiled kernel, on floats of every kind, against the semantics." fun _ => both subK rfl rfl,
  mk here% "mul" .exactCore Gaps.printedC "x * y in a compiled kernel, on floats of every kind, against the semantics." fun _ => both mulK rfl rfl,
  mk here% "compare-min-max-abs-neg" .exactCore Gaps.printedC
    "Comparisons, min, max, abs and negation in a compiled kernel, on zeros of both signs, infinities, NaN and \
    subnormals, against the semantics." fun _ => both exactK rfl rfl,
  mk here% "no-contraction" .claimed Gaps.printedC
    "x * y + x in a compiled kernel: a C compiler may fuse it into one fused multiply-add, which rounds once. \
    NumLean compiles with -ffp-contract=off; checks the unfused result." fun _ => both mulAddK rfl rfl,
  mk here% "inexact-literals" .exactCore Gaps.printedC
    "Literals that are not exact in binary (0.1, 1.0000001, 1/3, 2^24 + 1) in a kernel: at Float32 a literal \
    printed as a double would make the arithmetic double and round twice." fun _ => both litK rfl rfl,
  mk here% "div" .claimed Gaps.printedC "x / y in a compiled kernel against the semantics." fun _ => both divK rfl rfl,
  mk here% "sqrt" .claimed Gaps.printedC "sqrt x in a compiled kernel against the semantics." fun _ => both sqrtK rfl rfl,
  mk here% "exp" .unspecified Gaps.printedC "exp x in a compiled kernel against the semantics; both call the C library." fun _ => both expK rfl rfl,
  mk here% "log" .unspecified Gaps.printedC "log x in a compiled kernel against the semantics; both call the C library." fun _ => both logK rfl rfl,
  mk here% "sin" .unspecified Gaps.printedC "sin x in a compiled kernel against the semantics; both call the C library." fun _ => both sinK rfl rfl,
  mk here% "cos" .unspecified Gaps.printedC "cos x in a compiled kernel against the semantics; both call the C library." fun _ => both cosK rfl rfl,
  mk here% "sin-cos" .unspecified Gaps.printedC
    "sin x + cos x * y: the C compiler may merge the two calls into one sincos, which need not give the bits of \
    sin and cos." fun _ => both sinCosK rfl rfl]

end NumLeanNativeFalse.Printed
