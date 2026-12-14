import NumLeanNativeFalse.Host.Printed

/-!
# The library primitives against their meaning, at their edges

Since NumLean `689934b8` a backend prints only the primitives of the closed set `LibOp`, each with a meaning
(`LibOp.spec`) and a text (`LibOp.tag`) that is trusted to compute it (gap `lib-op-text`). Each kernel here calls
the primitives of one group, the work item `gid` choosing the operation and the operands' half to show, and is
launched against the semantics at every compiled code valid for the launch:

* the unsigned operations of 32 and 64 bits (`+ - * / %`, the bitwise ones, shifts by `0` to `2^32 - 1`, the
  comparisons) on operands at the edges, where C leaves division by zero and wide shifts undefined;
* the conversions `u32(i)`, `u64(i)` of integers past the widths and negative, `int(u)` (whose range forces 64-bit
  integers, or the semantics for `u64`), `widen`, `narrow`, the literals reduced modulo the width;
* `ureal(u)` of `u64` at `Float32`, where a conversion through `double` would round twice;
* `fma(a, x, y)` at the inputs where computing it in `double` and rounding to `float` gives other bits, and on
  floats of every kind;
* `tanh(x)` at its extremes (zeros, subnormals, the saturation, infinities, NaN);
* the small arrays of integers (`ivec`, `+ - *`, a component at a computed index, outside the array too) with
  components at the edges of 32 and 64 bits.

The same kernels run on the device in `Device/LibOps.lean`.
-/

namespace NumLeanNativeFalse.LibOps

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse.Printed

/-! ### Kernels -/

/-- `u32` operations: the work item `gid` computes the operation `gid % 14` of the parameters; the result as two
halves of 16 bits (exact in every real). -/
@[kernel_extern] def u32ops : ElemKernel .real := kernel% (a b : u32) [x] =>
  let k := gid % 14
  let mut r : u32 := 0
  if k == 0 then r := a + b
  if k == 1 then r := a - b
  if k == 2 then r := a * b
  if k == 3 then r := a / b
  if k == 4 then r := a % b
  if k == 5 then r := a &&& b
  if k == 6 then r := a ||| b
  if k == 7 then r := a ^^^ b
  if k == 8 then r := a <<< b
  if k == 9 then r := a >>> b
  if k == 10 then r := select(a < b, 1, 0)
  if k == 11 then r := select(a <= b, 1, 0)
  if k == 12 then r := select(a == b, 1, 0)
  if k == 13 then r := select(a != b, 1, 0)
  return ureal(r >>> 16) * 65536.0 + ureal(r &&& 65535)

/-- `u64` operations, the result as four quarters of 16 bits (the work item `gid` shows the quarter `gid / 14 % 4`). -/
@[kernel_extern] def u64ops : ElemKernel .real := kernel% (a b : u64) [x] =>
  let k := gid % 14
  let q := (gid / 14) % 4
  let mut r : u64 := 0
  if k == 0 then r := a + b
  if k == 1 then r := a - b
  if k == 2 then r := a * b
  if k == 3 then r := a / b
  if k == 4 then r := a % b
  if k == 5 then r := a &&& b
  if k == 6 then r := a ||| b
  if k == 7 then r := a ^^^ b
  if k == 8 then r := a <<< b
  if k == 9 then r := a >>> b
  if k == 10 then r := select(a < b, 1, 0)
  if k == 11 then r := select(a <= b, 1, 0)
  if k == 12 then r := select(a == b, 1, 0)
  if k == 13 then r := select(a != b, 1, 0)
  let mut s : u64 := r
  if q == 1 then s := r >>> 16
  if q == 2 then s := r >>> 32
  if q == 3 then s := r >>> 48
  return ureal(narrow(s) &&& 65535)

/-- Conversions between `int`, `u32` and `u64`, and literals: the result as halves of 16 bits of a `u32`. -/
@[kernel_extern] def convs : ElemKernel .real := kernel% (i : int) (a : u32) (b : u64) [x] =>
  let k := gid % 10
  let mut r : u32 := 0
  if k == 0 then r := u32(i)
  if k == 1 then r := narrow(u64(i))
  if k == 2 then r := narrow(u64(i) >>> 32)
  if k == 3 then r := narrow(widen(a) * widen(a) >>> 32)
  if k == 4 then r := narrow(b)
  if k == 5 then r := narrow(b >>> 32)
  if k == 6 then r := u32(int(a) * 3 - 7)
  if k == 7 then r := a + 4294967297
  if k == 8 then r := narrow(b + 18446744073709551617)
  if k == 9 then r := u32(int(a) - i)
  return ureal(r >>> 16) * 65536.0 + ureal(r &&& 65535)

/-- `int(u)` of a `u64`: its range is `[0, 2^64)`, which no machine integer of a launch holds. -/
@[kernel_extern] def intOfU64 : ElemKernel .real := kernel% (b : u64) [x] =>
  let v := int(b) % 65536
  return real(v)

/-- `ureal(u)` of a `u64` and of a `u32`: a real, rounded once. -/
@[kernel_extern] def urealK : ElemKernel .real := kernel% [t : u64] =>
  return ureal(t[gid]) + ureal(narrow(t[gid])) * 0.0

/-- `fma(a, x, y)` of three buffers. -/
@[kernel_extern] def fmaK : ElemKernel .real := kernel% [a, x, y] =>
  return fma(a[gid], x[gid], y[gid])

/-- `tanh(x)`. -/
@[kernel_extern] def tanhK : ElemKernel .real := kernel% [x] =>
  return tanh(x[gid])

/-- Small arrays of integers: `ivec`, `+ - *`, components at computed indices (also outside), written and read. -/
def ivecK : ElemKernel .real := kernel% (a b : int) [x] =>
  let p : int[3] := ivec(a, b, gid - 3)
  let mut q : int[3] := p * p
  q[gid % 5 - 1] := q[(gid + 1) % 4] + p[2]
  let s := q + p - ivec(b, a, 1)
  let k := gid % 4
  return real(select(k == 0, s[0], select(k == 1, s[1], select(k == 2, s[2], q[gid % 7 - 2]))))

-- The host compiles no kernel with a small array of integers in a variable: `Kernel.bound` gives none, so the
-- attribute refuses it, and the operations of small arrays of integers reach compiled code only on a device.
/--
error: kernel_extern: the integers of `NumLeanNativeFalse.LibOps.ivecK` have no bound (`Kernel.bound` is `none`: see `Machine/Bound.lean` for what the analysis does not bound), so no launch of it could run the C.
-/
#guard_msgs in
attribute [kernel_extern] ivecK

/-! ### Operands -/

def u32Edges : List UInt32 := [0, 1, 2, 7, 31, 32, 33, 63, 64, 65, 2147483647, 2147483648, 4294967295, 4294967294,
  0xdeadbeef, 65536]
def u64Edges : List UInt64 := [0, 1, 2, 31, 32, 63, 64, 65, 127, 4294967295, 4294967296, 9223372036854775807,
  9223372036854775808, 18446744073709551615, 0xdeadbeefcafef00d, 4294967297]
def intEdges : List Int := [0, 1, -1, 2147483647, -2147483648, 2147483648, 4294967295, 4294967296, -4294967296,
  9223372036854775807, -9223372036854775808, 18446744073709551616, -18446744073709551617, 12345678901234567890123]

/-- Values of `u64` where `(float)(double)u` and `(float)u` differ: `2^63 + 2^39 + 1` rounds up as a `float`, and to
the even `2^63` through a `double`; and others above `2^53`. -/
def u64ToFloat : Array UInt64 := #[9223372036854775808 + 549755813888 + 1, 9223372036854775808 + 549755813888,
  9223372036854775808 + 549755813888 - 1, 18446744073709551615, 9007199254740993, 9007199254740995,
  0x0000010000008001, 0x8000008000000001, 16777217, 16777219, 4294967295, 0]

/-- Triples where `fma` computed in `double` and rounded to `float` gives other bits than `fmaf`:
`(1 + 2^-12)^2 + 2^-60` is just above the midpoint `1 + 2^-11 + 2^-24` of two floats; through a `double` the `2^-60`
is lost, and the tie goes to the even neighbour. -/
def fmaHard : List (UInt32 × UInt32 × UInt32) := [(0x3f800800, 0x3f800800, 0x21800000),
  (0xbf800800, 0x3f800800, 0xa1800000), (0x3f800800, 0x3f800800, 0xa1800000), (0x3f800800, 0x3f800800, 0),
  (0x4b800001, 0x3f800001, 0x00000001), (0x7f7fffff, 0x40000000, 0xff7fffff), (0x7f800000, 0, 0x3f800000),
  (0x7fc00000, 0x3f800000, 0x7f800000), (0x00000001, 0x3f000000, 0), (0x00000003, 0x3f000000, 0x80000000)]

def fmaHard64 : List (UInt64 × UInt64 × UInt64) := [(0x3ff0000008000000, 0x3ff0000008000000, 0x3800000000000000),
  (0x7fefffffffffffff, 0x4000000000000000, 0xffefffffffffffff), (0x7ff0000000000000, 0, 0x3ff0000000000000),
  (0x0000000000000001, 0x3fe0000000000000, 0)]

def tanhEdges32 : Array UInt32 := #[0, 0x80000000, 1, 0x80000001, 0x00800000, 0x33800000, 0x39800000, 0x3c000000,
  0x3e800000, 0x3f000000, 0x3f0ccccd, 0x3f19999a, 0x3f800000, 0x40000000, 0x41000000, 0x41100000, 0x41200000,
  0x41300000, 0x41900000, 0x41a00000, 0x42000000, 0x7f7fffff, 0x7f800000, 0xff800000, 0x7fc00000, 0xbf000000,
  0xc1100000, 0xc1300000, 0xff7fffff]

def tanhEdges64 : Array UInt64 := #[0, 0x8000000000000000, 1, 0x8000000000000001, 0x3e40000000000000,
  0x3fd0000000000000, 0x3fe0000000000000, 0x3fe1999999999999, 0x3ff0000000000000, 0x4030000000000000,
  0x4033000000000000, 0x4036000000000000, 0x4040000000000000, 0x7fefffffffffffff, 0x7ff0000000000000,
  0xfff0000000000000, 0x7ff8000000000000, 0xc033000000000000]

/-! ### Tests -/

def mk (loc name : String) (layer : Layer) (doc : String) (run : Unit → IO Outcome) : Test :=
  { name := s!"lib-op/{name}", target := target% KernelLang.Host.Compiled.trustedCall,
    breaks := some (theorem% KernelLang.Host.Compiled.Lemmas.runAt_eq), layer, gap := Gaps.libOpText, doc, run, loc }

/-- A tensor of `n` reals of the given bits. -/
def t32 (xs : Array UInt32) : Tensor Float32 (Fin xs.size) := Tensor.ofFn fun i => Float32.ofBits xs[i]
def t64 (xs : Array UInt64) : Tensor Float (Fin xs.size) := Tensor.ofFn fun i => Float.ofBits xs[i]

def u32Cases (_ : Unit) : List (String × Outcome) := Id.run do
  let x := marks p64 4
  let mut os := []
  for a in u32Edges do
    for b in u32Edges do
      os := os ++ [(s!"a={a} b={b}", launch p64 u32ops.host64 (a, (b, ())) (AnyBuf.ofTensor x, ()) [14] (vec 14 fun _ => 0))]
  return os

def u64Cases (_ : Unit) : List (String × Outcome) := Id.run do
  let x := marks p64 4
  let mut os := []
  for a in u64Edges do
    for b in u64Edges do
      os := os ++ [(s!"a={a} b={b}", launch p64 u64ops.host64 (a, (b, ())) (AnyBuf.ofTensor x, ()) [56] (vec 56 fun _ => 0))]
  return os

def convCases (_ : Unit) : List (String × Outcome) := Id.run do
  let x := marks p64 4
  let mut os := []
  for i in intEdges do
    for a in [(0 : UInt32), 1, 2147483648, 4294967295] do
      for b in [(0 : UInt64), 4294967296, 18446744073709551615] do
        os := os ++ [(s!"i={i} a={a} b={b}", launch p64 convs.host64 (i, (a, (b, ()))) (AnyBuf.ofTensor x, ()) [10] (vec 10 fun _ => 0))]
  for b in u64Edges do
    os := os ++ [(s!"int(u64) b={b}", launch p64 intOfU64.host64 (b, ()) (AnyBuf.ofTensor x, ()) [3] (vec 3 fun _ => 0))]
  return os

def tests : List Test := [
  mk here% "u32" .plumbing
    "+ - * / % &&& ||| ^^^ <<< >>> < <= == != of u32 on 16 edges each (0, 1, 31, 32, 33, 63, 64, 2^31, 2^32 - 1, …), \
    division by zero and shifts by the width or more included, against Lean's UInt32." fun _ => do
    return cases (u32Cases ()),
  mk here% "u64" .plumbing
    "The same for u64 on 16 edges each (2^63, 2^64 - 1, shifts by 64 and more), against Lean's UInt64." fun _ => do
    return cases (u64Cases ()),
  mk here% "conversions" .plumbing
    "u32(i), u64(i) of integers past both widths and negative, widen, narrow, int(u32) (64-bit integers), \
    literals reduced modulo the width (4294967297 as a u32, 2^64 + 1 as a u64), and int(u64) (the semantics)." fun _ => do
    return cases (convCases ()),
  mk here% "ureal-u64" .exactCore
    "ureal(u) of a u64 at Float32 and Float64, at values where (float)(double)u rounds twice (2^63 + 2^39 + 1): the \
    meaning is the natural number cast to the real, rounded once." fun _ => do
    let t : Tensor UInt64 (Fin u64ToFloat.size) := Tensor.ofFn fun i => u64ToFloat[i]
    let n := u64ToFloat.size
    return cases [("Float32", launch p32 urealK.host32 () (AnyBuf.ofUInt64 t, ()) [n] (vec n fun _ => 0)),
      ("Float64", launch p64 urealK.host64 () (AnyBuf.ofUInt64 t, ()) [n] (vec n fun _ => 0))],
  mk here% "fma" .claimed
    "fma(a, x, y) at triples where fma in double rounded to float gives other bits than fmaf ((1 + 2^-12)^2 + \
    2^-60), at the ends of the range and on infinities and NaN, and on floats of every kind, against ROps.fma \
    (Float32.fma, Float.fma: one rounding)." fun _ => do
    let n := 4096
    let a32 := t32 (fmaHard.map (·.1)).toArray
    let x32 := t32 (fmaHard.map (·.2.1)).toArray
    let y32 := t32 (fmaHard.map (·.2.2)).toArray
    let a64 := t64 (fmaHard64.map (·.1)).toArray
    let x64 := t64 (fmaHard64.map (·.2.1)).toArray
    let y64 := t64 (fmaHard64.map (·.2.2)).toArray
    return cases [
      ("Float32, hard cases", launch p32 fmaK.host32 () (AnyBuf.ofTensor a32, AnyBuf.ofTensor x32, AnyBuf.ofTensor y32, ())
        [fmaHard.length] (vec fmaHard.length fun _ => 0)),
      ("Float64, hard cases", launch p64 fmaK.host64 () (AnyBuf.ofTensor a64, AnyBuf.ofTensor x64, AnyBuf.ofTensor y64, ())
        [fmaHard64.length] (vec fmaHard64.length fun _ => 0)),
      ("Float32, every kind", launch p32 fmaK.host32 () (AnyBuf.ofTensor (floats32 n 1), AnyBuf.ofTensor (floats32 n 2),
        AnyBuf.ofTensor (floats32 n 3), ()) [n] (vec n fun _ => 0)),
      ("Float64, every kind", launch p64 fmaK.host64 () (AnyBuf.ofTensor (floats64 n 1), AnyBuf.ofTensor (floats64 n 2),
        AnyBuf.ofTensor (floats64 n 3), ()) [n] (vec n fun _ => 0))],
  mk here% "tanh" .unspecified
    "tanh(x) at its extremes (zeros, subnormals, 0.55 where libraries switch algorithm, 9 to 20 where it saturates, \
    the largest floats, infinities, NaN) and on floats of every kind, against ROps.tanh (the C library's tanh, \
    tanhf); both sides call the same C library." fun _ => do
    let n := 4096
    return cases [("Float32 edges", launch p32 tanhK.host32 () (AnyBuf.ofTensor (t32 tanhEdges32), ()) [tanhEdges32.size]
        (vec tanhEdges32.size fun _ => 0)),
      ("Float64 edges", launch p64 tanhK.host64 () (AnyBuf.ofTensor (t64 tanhEdges64), ()) [tanhEdges64.size]
        (vec tanhEdges64.size fun _ => 0)),
      ("Float32", launch p32 tanhK.host32 () (AnyBuf.ofTensor (floats32 n 1), ()) [n] (vec n fun _ => 0)),
      ("Float64", launch p64 tanhK.host64 () (AnyBuf.ofTensor (floats64 n 1), ()) [n] (vec n fun _ => 0))],
  mk here% "int-vectors" .plumbing
    "A kernel with small arrays of integers (ivec, + - *, components at computed indices): Kernel.bound gives no \
    bound, so @[kernel_extern] refuses it; on the host these primitives run only in the semantics."
    (rejectedAtBuild "@[kernel_extern] on ivecK (#guard_msgs: no bound)")]

end NumLeanNativeFalse.LibOps
