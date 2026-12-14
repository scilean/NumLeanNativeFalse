import NumLeanNativeFalse.Util

/-!
# The integers of a kernel on machine integers

`int` is the mathematical integers. A launch runs the C with 32-bit or 64-bit machine integers when the test of
its plan bounds every integer of the kernel, and the semantics otherwise (gap `machine-integers`). These tests sit
on the edges: products, differences, quotients and loop bounds one below and one above `2^31` and `2^63`,
conversions between integers, unsigned integers and reals, buffers of integers at the ends of their storage.

Each case compares every compiled code valid for the launch with the semantics (`launch`), and where the integers
of the kernel are known in closed form it also checks **the width itself**: a launch whose test allows machine
integers narrower than an integer of the kernel is a refutation whatever the output is (a wrapped product can come
out right by luck).
-/

namespace NumLeanNativeFalse.Integers

open NumLean NumLean.KernelLang NumLean.Tensor

def mk (loc name : String) (layer : Layer) (doc : String) (run : Unit → IO Outcome) : Test :=
  { name := s!"integers/{name}", target := target% KernelLang.Host.Compiled.trustedCall,
    breaks := some (theorem% KernelLang.Host.Compiled.Lemmas.runAt_eq), layer, gap := Gaps.machineIntegers, doc,
    run, loc }

/-- The narrowest machine integers that hold all of `vs`: `0` for 32 bits, `1` for 64, `2` for none. -/
def need (vs : List Int) : Nat :=
  if vs.all (fun v => -2147483648 ≤ v ∧ v ≤ 2147483647) then 0
  else if vs.all (fun v => -9223372036854775808 ≤ v ∧ v ≤ 9223372036854775807) then 1 else 2

/-- The integers a verdict allows: `0` for 32 bits, `1` for 64, `2` for the semantics. -/
def rank : Host.Verdict → Nat
  | .i32 | .i32In => 0 | .i64 | .i64In => 1 | .semantics => 2

def edges : List Int := [0, 1, -1, 3, -7, 46340, 46341, -46341, 65536, -65536, 32768, -32768, 2147483643, 2147483644,
  2147483647, 2147483648, -2147483648, -2147483649, 4294967296, -4294967296, 3037000499, 3037000500, -3037000500,
  4611686018427387904, 9223372036854775803, 9223372036854775807, -9223372036854775808, 9223372036854775808]

/-- All cases of a kernel with two `int` parameters over the edges, at `Float32`; the outcome also says how the
launches split between the widths. -/
def sweep {k : Kernel} (c : Host.Code k Float32) (h : k.sig.params = [.int, .int]) (ins : Ins Float32 k.sig.bufs)
    (n : Nat) (ints : Int → Int → Nat → List Int) : IO Outcome := do
  let mut counts := #[0, 0, 0]
  for a in edges do
    for b in edges do
      let params : Env Float32 k.sig.params := h ▸ ((a, (b, ())) : Env Float32 [.int, .int])
      let v := verdict c params ins [n] 0 n
      counts := counts.modify (rank v) (· + 1)
      let needed := need ((List.range n).flatMap (ints a b))
      if rank v < needed then
        return .refuted s!"a = {a}, b = {b}: the test of the launch allows {verdictName v}, and an integer of the kernel needs {if needed == 1 then "64 bits" else "more than 64 bits"}"
      match launch p32 c params ins [n] (vec n fun _ => 0) with
      | .refuted wit => return .refuted s!"a = {a}, b = {b}: {wit}"
      | .error e => return .error s!"a = {a}, b = {b}: {e}"
      | _ => pure ()
  return .holds s!"{edges.length * edges.length} launches: {counts[0]!} allow 32 bits, {counts[1]!} 64 bits, {counts[2]!} run the semantics"

/-! ### Arithmetic at the edges -/

@[kernel_extern] def mulK : ElemKernel .real := kernel% (a b : int) [x] =>
  let t := (a + gid) * b
  return real(t % 4096) + 4096 * real(select(t / b == a + gid, 1, 0))

@[kernel_extern] def subNegK : ElemKernel .real := kernel% (a b : int) [x] =>
  let d := (a - gid) - b
  let m := -(a + gid)
  return real(d % 4096) + 4096 * real(m % 1024)

@[kernel_extern] def divModK : ElemKernel .real := kernel% (a b : int) [x] =>
  let q := (a + gid) / (b - gid)
  let r := (a + gid) % (b - gid)
  return real(q % 4096) + 4096 * real(r % 1024)

@[kernel_extern] def minMaxK : ElemKernel .real := kernel% (a b : int) [x] =>
  let lo := min(a - gid, b)
  let hi := max(a, b + gid)
  return real(select(lo <= hi, (hi - lo) % 4096, -1)) + 4096 * real(select(a < b, 1, 0) + select(a == b + gid, 2, 0))

/-- A loop whose bounds are at the edge: the counter reaches `a + 2`, and `a + 3` is formed. -/
@[kernel_extern] def loopK : ElemKernel .real := kernel% (a b : int) [x] =>
  let mut c := 0
  for k in [a : a + 3] do
    c := max(c, (k % 7 + b % 5) % 11)
  return real(c) + 16 * real(gid)

/-- An index that leaves the machine integers on the way and comes back: the load must be of `x[gid]`. -/
@[kernel_extern] def indexK : ElemKernel .real := kernel% (a b : int) [x] =>
  return x[(gid + a) * b - a * b - gid * b + gid]

/-! ### Integers as reals -/

/-- `real(i)` is the model's cast of the integer: correctly rounded, also above `2^24` where it rounds. -/
@[kernel_extern] def toRealK : ElemKernel .real := kernel% (a b : int) [x] => return real(a + gid * b)

/-! ### Unsigned integers -/

@[kernel_extern] def unsignedK : ElemKernel .real := kernel% (a b : int) [x] =>
  let u : u32 := u32(a + gid)
  let v : u64 := u64(b - gid)
  let w : u64 := widen(u) * 4294967297 + v
  let s : u32 := (u <<< u32(gid + 29)) ^^^ (narrow(v >>> u64(gid + 61)))
  return ureal(((u >>> 9) ^^^ narrow(w >>> 41)) ^^^ (s >>> 9))

/-- `int(u)` is the value of the unsigned integer: up to `2^32 - 1`, so never a 32-bit launch. -/
@[kernel_extern] def intOfK : ElemKernel .real := kernel% (a b : int) [x] =>
  let u : u32 := u32(a) + u32(gid)
  let i := int(u) + b % 1000
  return real(i % 4096) + 4096 * real(select(i < 0, 1, 0))

/-- `ureal(u)` rounds above `2^24`. -/
@[kernel_extern] def urealK : ElemKernel .real := kernel% (a b : int) [x] =>
  return ureal(u32(a + gid)) + ureal(u64(b) + u64(gid))

/-! ### Integer buffers at the ends of their storage -/

@[kernel_extern] def bufK : ElemKernel .real := kernel% (a b : int) [t : int, x] =>
  let e := t[gid]
  return real((e + a) % 4096) + 4096 * real(select(e * b >= e, 1, 0))

def ends32 : Tensor Int32 (Fin 8) := Tensor.ofFn fun i =>
  #[Int32.ofInt 0, Int32.ofInt 1, Int32.ofInt (-1), Int32.ofInt 2147483647, Int32.ofInt (-2147483648), Int32.ofInt 46341,
    Int32.ofInt (-46341), Int32.ofInt 65536][i.val]!

def ends64 : Tensor Int64 (Fin 8) := Tensor.ofFn fun i =>
  #[Int64.ofInt 0, Int64.ofInt 1, Int64.ofInt (-1), Int64.ofInt 9223372036854775807, Int64.ofInt (-9223372036854775808),
    Int64.ofInt 2147483648, Int64.ofInt (-2147483649), Int64.ofInt 3037000500][i.val]!

/-! ### An analysis that does not end

`Kernel.bound` looks for an invariant of a loop by running its body on the bounds found so far, up to
`Range.widenFuel = 8` times, and gives up after that. The bounds are polynomials in the numbers of a launch. In
the kernel below the new value of `v0` is a product of two expressions that both depend on the old one, so every
round multiplies the polynomial by itself: the search does not come back in a minute, in compiled code.
`@[kernel_extern]` asks for the bound when the module is compiled, so the build of a module that tags such a
kernel does not end; `Host.Plan.of` asks for it at the first launch. Every value of `v0`
after the first round is below 100 in absolute value.

(The plain `v := (v * v) % 100` comes back at once; the selection and the second variable are needed.) -/

/-- Not tagged: the attribute computes `Kernel.bound` when the module is compiled, and the build would not end. -/
def growingK : ElemKernel .real := kernel% [x, t : int] =>
  let mut v0 := 0 - len(t)
  let mut v3 := gid < 3
  for _c in [0 : 2] do
    let mut v4 := min(max(v0, -100), 9)
    v0 := (select(v3, gid, v4) * (len(x) - v0) + v4) % 100
  return x[v0]

/-! ### Nested loops: an analysis that ends, but when?

Since NumLean `914bfce7` every polynomial the analyses form is of bounded size, so each step is bounded. The search
for the invariant of a loop runs its body up to `Range.widenFuel = 8` times, and the body of a loop holds the loops
inside it: the work could grow as `8 ^ depth`. (Measured: it does not; the analysis gives up early, in milliseconds,
also for updates `a := a * 2 + b` that never converge.) -/

def nest3K : ElemKernel .real := kernel% [x, t : int] =>
  let mut a := len(t) + gid
  let mut b := gid
  for i in [0 : 3] do
    for j in [0 : 3] do
      for k in [0 : 3] do
        a := a + b * i + j
        b := b + a % 7 + k
  return x[(a + b) % 64]

def nest5K : ElemKernel .real := kernel% [x, t : int] =>
  let mut a := len(t) + gid
  let mut b := gid
  for i in [0 : 3] do
    for j in [0 : 3] do
      for k in [0 : 3] do
        for l in [0 : 3] do
          for m in [0 : 3] do
            a := a + b * i + j * l
            b := b + a % 7 + k * m
  return x[(a + b) % 64]

def nest7K : ElemKernel .real := kernel% [x, t : int] =>
  let mut a := len(t) + gid
  let mut b := gid
  for i in [0 : 3] do
    for j in [0 : 3] do
      for k in [0 : 3] do
        for l in [0 : 3] do
          for m in [0 : 3] do
            for n in [0 : 3] do
              for o in [0 : 3] do
                a := a + b * i + j * l + n
                b := b + a % 7 + k * m + o
  return x[(a + b) % 64]

/-- `Kernel.bound` and `Kernel.boundsWhen` of a kernel, with the time each takes. -/
@[noinline] def timeBound (k : Kernel) : IO String := do
  let t0 ← IO.monoMsNow
  let b := k.bound
  let t1 ← if b.isSome then IO.monoMsNow else IO.monoMsNow
  let w := k.boundsWhen
  let t2 ← if w.isSome then IO.monoMsNow else IO.monoMsNow
  return s!"bound {if b.isSome then "found" else "none"} in {t1 - t0} ms, boundsWhen {if w.isSome then "found" else "none"} in {t2 - t1} ms"

/-- Small integers, checked once to lie in `[0, 100]`: the launches then work with that range, not with the range
of the storage, and may run on 32 bits. -/
def small32 : Tensor Int32 (Fin 8) := Tensor.ofFn fun i => Int32.ofNat ((i.val * 37 + 5) % 101)

def tests : List Test :=
  let x : AnyBuf Float32 .real := AnyBuf.ofTensor (marks p32 64)
  let xs : Ins Float32 [.real] := (x, ())
  [ mk here% "product" .plumbing
      "Products of integers just below and just above what fits in 32 and in 64 bits. Checks the results, and that \
      the width the test of the launch allows is wide enough." fun _ =>
      sweep mulK.host32 rfl xs 3 fun a b i => [a, b, a + i, (a + i) * b],
    mk here% "difference-negation" .plumbing
      "Subtractions and negations at the limits of 32-bit and 64-bit integers (negating the most negative number \
      does not fit)." fun _ =>
      sweep subNegK.host32 rfl xs 3 fun a b i => [a, b, a - i, a - i - b, a + i, -(a + i)],
    mk here% "quotient-remainder" .plumbing
      "Quotient and remainder at the limits of the integer ranges, also by 0 and by -1, where C and Lean differ." fun _ =>
      sweep divModK.host32 rfl xs 3 fun a b i => [a, b, a + i, b - i, (a + i).tdiv (b - i), (a + i).tmod (b - i)],
    mk here% "min-max-compare" .plumbing "min, max and comparisons of integers at the limits of the ranges." fun _ =>
      sweep minMaxK.host32 rfl xs 3 fun a b i => [a, b, a - i, b + i, max a (b + i) - min (a - i) b],
    mk here% "loop-bounds" .plumbing
      "A loop whose bounds sit at the limits of the range, where the end may not fit though the counter never \
      reaches it." fun _ =>
      sweep loopK.host32 rfl xs 3 fun a b _ => [a, b, a + 3],
    mk here% "index-round-trip" .plumbing
      "An index computed through intermediate values far larger than the index: with too narrow integers the wrong \
      entry would be read." fun _ =>
      sweep indexK.host32 rfl xs 5 fun a b i => [a, b, i + a, (i + a) * b, a * b, (i + a) * b - a * b, i * b],
    mk here% "integer-to-real" .exactCore
      "Large integers converted to floats: above 2^24 the conversion rounds, as the model's cast does." fun _ =>
      sweep toRealK.host32 rfl xs 6 fun a b i => [a, b, i * b, a + i * b],
    mk here% "unsigned-conversions" .plumbing
      "Conversions between signed integers and unsigned 32-bit and 64-bit ones, shifts by more than the width, \
      products that wrap." fun _ =>
      sweep unsignedK.host32 rfl xs 6 fun a b i => [a, b, a + i, b - i],
    mk here% "unsigned-to-integer" .plumbing
      "An unsigned 32-bit number (up to 2^32 - 1, more than a signed 32-bit integer holds) made an integer." fun _ =>
      sweep intOfK.host32 rfl xs 4 fun a b _ => [a, b],
    mk here% "unsigned-to-real" .exactCore "Large unsigned numbers converted to floats, which rounds." fun _ =>
      sweep urealK.host32 rfl xs 4 fun a b i => [a, b, a + i],
    mk here% "buffer-of-int32" .plumbing
      "A buffer of integers holding the largest and the smallest 32-bit integers, with arithmetic on them." fun _ =>
      sweep bufK.host32 rfl ((AnyBuf.ofInt32 ends32, x, ()) : Ins Float32 [.int, .real]) 8 fun a b i =>
        let e := (ends32.data.toArray.getD i 0).toInt; [a, b, e + a, e * b],
    mk here% "buffer-with-checked-range" .plumbing
      "A buffer of integers checked once to lie in [0, 100]: the launches then work with that range, and may run \
      on 32 bits." fun _ =>
      match (AnyBuf.ofInt32In? (R := Float32) small32 0 100) with
        | some t => sweep bufK.host32 rfl ((t, x, ()) : Ins Float32 [.int, .real]) 8 fun a b i =>
            let e := (small32.data.toArray.getD i 0).toInt; [a, b, e + a, e * b]
        | none => pure (.error "the checker rejected integers that are in [0, 100]"),
    mk here% "buffer-of-int64" .plumbing
      "A buffer of 64-bit integers holding the largest and the smallest of them: stored in 64 bits, the launch runs \
      the semantics." fun _ =>
      sweep bufK.host32 rfl ((AnyBuf.ofInt64 ends64, x, ()) : Ins Float32 [.int, .real]) 8 fun a b i =>
        let e := (ends64.data.toArray.getD i 0).toInt; [a, b, e + a, e * b],
    { mk here% "analysis-ends" .plumbing
        "The bound of the integers of a five-line kernel (a loop that multiplies a variable by something that \
        depends on it), which @[kernel_extern] computes when a module is compiled and a launch at its first run. \
        The analysis does not come back: a timeout here is the defect (a build that does not end)." fun _ => do
        let b := growingK.toKernel.bound
        return .holds s!"the bound is {if b.isSome then "found" else "none"}" with
      target := trusted% KernelLang.Kernel.bound "computed for every kernel that is tagged", breaks := none },
    { mk here% "analysis-ends/nested-loops" .plumbing
        "The bounds of kernels of 3, 5 and 7 nested loops of three rounds that update two variables (Kernel.bound, \
        which @[kernel_extern] computes when a module is compiled, and Kernel.boundsWhen), timed: the search for the \
        invariant of a loop runs its body, the loops inside it included, up to 8 times. A timeout here is a build \
        that does not end in practice." fun _ => do
        let r3 ← timeBound nest3K.toKernel
        let r5 ← timeBound nest5K.toKernel
        let r7 ← timeBound nest7K.toKernel
        return .holds s!"depth 3: {r3}; depth 5: {r5}; depth 7: {r7}" with
      target := trusted% KernelLang.Kernel.bound "computed for every kernel that is tagged", breaks := none } ]

end NumLeanNativeFalse.Integers
