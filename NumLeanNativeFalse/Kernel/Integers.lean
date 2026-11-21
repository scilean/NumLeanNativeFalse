import NumLeanNativeFalse.Kernel.RunCL32

/-!
# Entry point `KernelLang.runCL32`: the integers of a kernel on machine integers

`int` is the mathematical integers; a launch runs on 32-bit or 64-bit machine integers when an analysis bounds
every integer of the kernel, and on the semantics itself otherwise. These tests sit on the edges: products,
differences, quotients and loop bounds one below and one above `2^31` and `2^63`, conversions between integers,
unsigned integers and reals, integer buffers at the ends of their storage.

Each case compares the device with the host, and where the integers of the kernel are known in closed form it
also checks **the width itself**: a launch on machine integers narrower than an integer of the kernel is a
refutation whatever the output is (a wrapped product can come out right by luck).
-/

namespace NumLeanNativeFalse.Integers

open KernelLang NumLean

def mk (loc name : String) (layer : Layer) (doc : String) (run : IO Outcome) : Test :=
  { name := s!"integers/{name}", target := target% KernelLang.runCL32,
    breaks := some (theorem% KernelLang.KernelOps.run_eq), layer, gap := Gaps.machineIntegers, doc, run, loc }

/-- The narrowest machine integers that hold all of `vs`: `0` for 32 bits, `1` for 64, `2` for none. -/
def need (vs : List Int) : Nat :=
  if vs.all (fun v => -2147483648 ≤ v ∧ v ≤ 2147483647) then 0
  else if vs.all (fun v => -9223372036854775808 ≤ v ∧ v ≤ 9223372036854775807) then 1 else 2

def rank : Option IntW → Nat
  | some .i32 => 0 | some .i64 => 1 | none => 2

/-- One case: the device against the host, and the width of the launch against the integers `ints i` that the
work item `i` forms. -/
def case {out : Ty} (k : Kernel out) (params : Env Float32 k.sig.params) (ins : Ins Float32 k.sig.bufs) (n : Nat)
    (ints : Nat → List Int := fun _ => []) : IO Outcome := do
  let w := k.launchWidth (Env.toDevice k.sig.params params) (insToDev32 k.sig.bufs ins) n [n]
  let needed := need ((List.range n).flatMap ints)
  if rank w < needed then
    return .refuted s!"the launch runs on {widthName w}, and an integer of the kernel needs {if needed == 1 then "64 bits" else "more than 64 bits"}"
  hostVsDevice k params ins n

def edges : List Int := [0, 1, -1, 3, -7, 46340, 46341, -46341, 65536, -65536, 32768, -32768, 2147483643, 2147483644,
  2147483647, 2147483648, -2147483648, -2147483649, 4294967296, -4294967296, 3037000499, 3037000500, -3037000500,
  4611686018427387904, 9223372036854775803, 9223372036854775807, -9223372036854775808, 9223372036854775808]

/-- All cases of a kernel with two `int` parameters over the edges; the outcome also says how the launches split. -/
def sweep {out : Ty} (k : Kernel out) (h : k.sig.params = [.int, .int]) (ins : Ins Float32 k.sig.bufs) (n : Nat)
    (ints : Int → Int → Nat → List Int) : IO Outcome := do
  let mut counts := #[0, 0, 0]
  for a in edges do
    for b in edges do
      let params : Env Float32 k.sig.params := h ▸ ((a, (b, ())) : Env Float32 [.int, .int])
      let w := k.launchWidth (Env.toDevice k.sig.params params) (insToDev32 k.sig.bufs ins) n [n]
      counts := counts.modify (rank w) (· + 1)
      match ← case k params ins n (ints a b) with
      | .refuted wit => return .refuted s!"a = {a}, b = {b}: {wit}"
      | _ => pure ()
  return .holds s!"{edges.length * edges.length} launches: {counts[0]!} on 32 bits, {counts[1]!} on 64 bits, {counts[2]!} on the semantics"

/-! ### Arithmetic at the edges -/

def mulK : Kernel .real := kernel% (a b : int) [x] =>
  let t := (a + gid) * b
  return real(t % 4096) + 4096 * real(select(t / b == a + gid, 1, 0))

def subNegK : Kernel .real := kernel% (a b : int) [x] =>
  let d := (a - gid) - b
  let m := -(a + gid)
  return real(d % 4096) + 4096 * real(m % 1024)

def divModK : Kernel .real := kernel% (a b : int) [x] =>
  let q := (a + gid) / (b - gid)
  let r := (a + gid) % (b - gid)
  return real(q % 4096) + 4096 * real(r % 1024)

def minMaxK : Kernel .real := kernel% (a b : int) [x] =>
  let lo := min(a - gid, b)
  let hi := max(a, b + gid)
  return real(select(lo <= hi, (hi - lo) % 4096, -1)) + 4096 * real(select(a < b, 1, 0) + select(a == b + gid, 2, 0))

/-- A loop whose bounds are at the edge: the counter reaches `a + 2`, and `a + 3` is formed. -/
def loopK : Kernel .real := kernel% (a b : int) [x] =>
  let mut c := 0
  for k in [a : a + 3] do
    c := max(c, (k % 7 + b % 5) % 11)
  return real(c) + 16 * real(gid)

/-- An index that leaves the machine integers on the way and comes back: the load must be of `x[gid]`. -/
def indexK : Kernel .real := kernel% (a b : int) [x] =>
  return x[(gid + a) * b - a * b - gid * b + gid]

/-! ### Integers as reals -/

/-- `real(i)` is the model's cast of the integer: correctly rounded, also above `2^24` where it rounds. -/
def toRealK : Kernel .real := kernel% (a b : int) [x] => return real(a + gid * b)

/-! ### Unsigned integers -/

def unsignedK : Kernel .real := kernel% (a b : int) [x] =>
  let u : u32 := u32(a + gid)
  let v : u64 := u64(b - gid)
  let w : u64 := widen(u) * 4294967297 + v
  let s : u32 := (u <<< u32(gid + 29)) ^^^ (narrow(v >>> u64(gid + 61)))
  return ureal(((u >>> 9) ^^^ narrow(w >>> 41)) ^^^ (s >>> 9))

/-- `int(u)` is the value of the unsigned integer: up to `2^32 - 1`, so never a 32-bit launch. -/
def intOfK : Kernel .real := kernel% (a b : int) [x] =>
  let u : u32 := u32(a) + u32(gid)
  let i := int(u) + b % 1000
  return real(i % 4096) + 4096 * real(select(i < 0, 1, 0))

/-- `ureal(u)` rounds above `2^24`. -/
def urealK : Kernel .real := kernel% (a b : int) [x] =>
  return ureal(u32(a + gid)) + ureal(u64(b) + u64(gid))

/-! ### Integer buffers at the ends of their storage -/

def bufK : Kernel .real := kernel% (a b : int) [t : int, x] =>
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
`Kernel.launchWidth` asks for the bound first, so the launch of such a kernel never starts. Every value of `v0`
after the first round is below 100 in absolute value.

(The plain `v := (v * v) % 100` comes back at once; the selection and the second variable are needed.) -/

def growingK : Kernel .real := kernel% [x, t : int] =>
  let mut v0 := 0 - len(t)
  let mut v3 := gid < 3
  for _c in [0 : 2] do
    let mut v4 := min(max(v0, -100), 9)
    v0 := (select(v3, gid, v4) * (len(x) - v0) + v4) % 100
  return x[v0]

/-- Small integers, checked once to lie in `[0, 100]`: the launches then work with that range, not with the range
of the storage, and may run on 32 bits. -/
def small32 : Tensor Int32 (Fin 8) := Tensor.ofFn fun i => Int32.ofNat ((i.val * 37 + 5) % 101)

def tests : List Test :=
  let x := v32 (marks 64)
  let xs : Ins Float32 [.real] := (x, ())
  [ mk here% "product" .plumbing
      "`(a + gid) * b` and its quotient by `b`, with `a` and `b` around the square roots of `2^31` and `2^63` and at the ends of both ranges; the width of the launch is checked against the product."
      (sweep mulK rfl xs 3 fun a b i => [a, b, a + i, (a + i) * b]),
    mk here% "difference-negation" .plumbing
      "`(a - gid) - b` and `-(a + gid)` at the ends of the ranges (the negation of the least integer does not fit)."
      (sweep subNegK rfl xs 3 fun a b i => [a, b, a - i, a - i - b, a + i, -(a + i)]),
    mk here% "quotient-remainder" .plumbing
      "`/` and `%` toward zero at the ends of the ranges, by `0`, `-1` and the least integer."
      (sweep divModK rfl xs 3 fun a b i => [a, b, a + i, b - i, (a + i).tdiv (b - i), (a + i).tmod (b - i)]),
    mk here% "min-max-compare" .plumbing "`min`, `max` and the comparisons at the ends of the ranges."
      (sweep minMaxK rfl xs 3 fun a b i => [a, b, a - i, b + i, max a (b + i) - min (a - i) b]),
    mk here% "loop-bounds" .plumbing
      "A loop from `a` to `a + 3` with `a` at the ends of the ranges: the bound `a + 3` is an integer of the kernel even where the counter never reaches it."
      (sweep loopK rfl xs 3 fun a b _ => [a, b, a + 3]),
    mk here% "index-round-trip" .plumbing
      "`x[(gid + a) * b - a * b - gid * b + gid]`: the index is `gid`, by way of products that leave the machine integers."
      (sweep indexK rfl xs 5 fun a b i => [a, b, i + a, (i + a) * b, a * b, (i + a) * b - a * b, i * b]),
    mk here% "integer-to-real" .exactCore
      "`real(a + gid * b)` up to `2^63`: above `2^24` the conversion rounds, and the device must round as the model does."
      (sweep toRealK rfl xs 6 fun a b i => [a, b, i * b, a + i * b]),
    mk here% "unsigned-conversions" .plumbing
      "`u32(i)` and `u64(i)` of negative and large integers, `widen`, `narrow`, shifts by the width and more, wrapping products; the result is below `2^24`."
      (sweep unsignedK rfl xs 6 fun a b i => [a, b, a + i, b - i]),
    mk here% "unsigned-to-integer" .plumbing
      "`int(u)` of a `u32` up to `2^32 - 1`, then integer arithmetic on it."
      (sweep intOfK rfl xs 4 fun a b _ => [a, b]),
    mk here% "unsigned-to-real" .exactCore
      "`ureal` of a `u32` and of a `u64`: above `2^24` the conversion rounds."
      (sweep urealK rfl xs 4 fun a b i => [a, b, a + i]),
    mk here% "buffer-of-int32" .plumbing
      "Elements of a buffer of 32-bit integers at the ends of their range, added to and multiplied by the parameters."
      (sweep bufK rfl ((AnyBuf.ofInt32 ends32, x, ()) : Ins Float32 [.int, .real]) 8 fun a b i =>
        let e := (ends32.data.toArray.getD i 0).toInt; [a, b, e + a, e * b]),
    mk here% "buffer-with-checked-range" .plumbing
      "A buffer of 32-bit integers whose elements were checked to lie in [0, 100] (`AnyBuf.ofInt32In?`): the analysis works with that range, so there are 32-bit launches that read it."
      (match (AnyBuf.ofInt32In? (R := Float32) small32 0 100) with
        | some t => sweep bufK rfl ((t, x, ()) : Ins Float32 [.int, .real]) 8 fun a b i =>
            let e := (small32.data.toArray.getD i 0).toInt; [a, b, e + a, e * b]
        | none => pure (.error "the checker rejected integers that are in [0, 100]")),
    { mk here% "analysis-ends" .plumbing
        "A loop of two rounds whose variable is multiplied by a selection that depends on it: the launch must return. The polynomial bound of the kernel is searched for before the launch, and the search must end."
        (hostVsDevice growingK () (x, (AnyBuf.ofInt32 ends32, ())) 16) with breaks := none },
    mk here% "buffer-of-int64" .plumbing
      "The same with a buffer of 64-bit integers at the ends of theirs."
      (sweep bufK rfl ((AnyBuf.ofInt64 ends64, x, ()) : Ins Float32 [.int, .real]) 8 fun a b i =>
        let e := (ends64.data.toArray.getD i 0).toInt; [a, b, e + a, e * b]) ]

end NumLeanNativeFalse.Integers
