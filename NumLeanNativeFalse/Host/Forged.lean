import NumLeanNativeFalse.Util
import NumLeanNativeFalse.Kernels

/-!
# What a launch is handed: a compiled kernel and buffers that are not what they say

`Host.Compiled.trustedCall` runs the C on what it is given. Two things it is given used to be believed, not checked:

* the value of `Host.Compiled`, whose calls `call32`, `call64` are believed to be the C of its kernel
  (gap `compiled-provenance`). Since NumLean `689934b8` it carries a `Host.Cert`, an opaque type that only trusted
  code inhabits: a `Host.Compiled` made by hand does not elaborate. The documented belief that remains (every
  certificate is made by the attribute) is shown at its edge: a certificate of a package's own `implemented_by`.
* the buffers of integers, whose elements (what the semantics reads), storage (what the C reads) and length
  were independent fields of `AnyBuf.ints`, `u32s`, `u64s` (gap `int-buffer-storage`). Since `689934b8` a buffer
  of integers is its storage (`IntStore`): the old forms do not elaborate, and what a user can still write is
  launched and compared with the semantics.

No floating-point arithmetic is involved: every test here is layer 0.
-/

namespace NumLeanNativeFalse.Forged

open NumLean NumLean.KernelLang NumLean.Tensor Kernels

def mk (loc name : String) (gap : Gap) (doc : String) (run : Unit → IO Outcome) (certified : Option String := none)
    (assumes : Option String := none) : Test :=
  { name := s!"forged/{name}", target := target% KernelLang.Host.Compiled.trustedCall,
    breaks := some (theorem% KernelLang.Host.Compiled.Lemmas.runAt_eq), layer := .plumbing, gap, doc, run, loc,
    certified, assumes }

/-! ### A compiled kernel that is not the C of its kernel -/

-- `compiled-made-by-hand`: every field but the certificate, as before `689934b8`.
/--
error: Fields missing: `cert`
-/
#guard_msgs in
example : Host.Compiled Float32 where
  k := copy.toKernel
  plan := fun _ => Host.Plan.of copy.toKernel
  plan_eq := rfl
  lit := Host.Plan.of copy.toKernel
  litOK := fun _ => (Host.Plan.of copy.toKernel).same (Host.Plan.of copy.toKernel)
  litOK_eq := rfl
  test0 := fun params ins gdims m proved => (Host.Plan.of copy.toKernel).test copy.toKernel params ins gdims 0 m proved
  test0_eq := fun _ _ _ _ _ => rfl
  call32 := fun out _ _ _ _ _ _ _ _ => out
  call64 := fun out _ _ _ _ _ _ _ _ => out

/-- The attribute's certificate is indexed by its kernel and its calls (the positive control: it is one for its
own), and it is no certificate for the calls of another kernel (below). -/
example : Host.Cert copy.kernel Float32 copy.call32i32 copy.call32i64 none := copy.cert32 ()

example : True := by
  fail_if_success
    have : Host.Cert readInts.kernel Float32 readInts.call32i32 readInts.call32i64 none := copy.cert32 ()
  trivial

/-- The calls of a `Host.Compiled` made by hand: the output, untouched. -/
def idCall : Host.Call copy.toKernel Float32 := fun out _ _ _ _ _ _ _ _ => out

-- `cert-by-choice`: `Host.Cert` is `Nonempty`, but a certificate by `Classical.choice` is no code.
/--
error: `Classical.choice` not supported by code generator; consider marking definition as `noncomputable`
-/
#guard_msgs in
def certByChoice : Host.Cert copy.toKernel Float32 idCall idCall none := Classical.choice inferInstance

/-- **A certificate made by this package's own trusted code** (`implemented_by` an `unsafe` constant): the belief
of NumLean is that no program does this. -/
unsafe def userCertImpl : Host.Cert copy.toKernel Float32 idCall idCall none := unsafeCast ()

@[implemented_by userCertImpl]
opaque userCert : Host.Cert copy.toKernel Float32 idCall idCall none

/-- **A `Host.Compiled` with the package's own certificate**: the kernel `copy`, its plan and its test as the
attribute makes them, and for the compiled code a function that returns the output buffer it is given. -/
def forgedCompiled : Host.Compiled Float32 where
  k := copy.toKernel
  plan := fun _ => Host.Plan.of copy.toKernel
  plan_eq := rfl
  lit := Host.Plan.of copy.toKernel
  litOK := fun _ => (Host.Plan.of copy.toKernel).same (Host.Plan.of copy.toKernel)
  litOK_eq := rfl
  test0 := fun params ins gdims m proved => (Host.Plan.of copy.toKernel).test copy.toKernel params ins gdims 0 m proved
  test0_eq := fun _ _ _ _ _ => rfl
  call32 := idCall
  call64 := idCall
  cert := userCert

/-! ### Buffers of integers -/

def zerosI32 (n : Nat) : Tensor Int32 (Fin n) := Tensor.ofFn fun _ => 0
def zerosU32 (n : Nat) : Tensor UInt32 (Fin n) := Tensor.ofFn fun _ => 0

/-- `elements-vs-storage`: elements that are `1` and a storage of zeros: `AnyBuf.ints` takes no elements. -/
example : True := by
  fail_if_success
    have := (AnyBuf.ints (R := Float32) 4 [4] (fun _ => 1) (.host (.i32 (zerosI32 4).data)) ⟨0, 1⟩ _ _)
  trivial

/-- `unsigned`: a buffer of `u32` whose storage is not of `u32`: its kind is checked by a proof. -/
example : True := by
  fail_if_success
    have := (AnyBuf.u32s (R := Float32) (.host (.i32 (zerosI32 4).data)) [4] rfl)
  trivial

/-- `longer-than-storage`: the number of elements is the storage's. -/
example : (AnyBuf.ofInt32 (R := Float32) (zerosI32 1)).size = 1 := (zerosI32 1).size_data

/-- A device storage needs a `DevInts`, which safe Lean cannot make. -/
example : True := by
  fail_if_success
    have : DevInts (.i32 (zerosI32 4).data) := by constructor
  trivial

/-- A device storage whose contents are not those its handle is indexed by: the handle has the type of its
contents, so the `Thunk` must compute them. -/
example (h : DevInts (.i32 (zerosI32 4).data)) : True := by
  fail_if_success
    have := IntStore.dev (Thunk.mk fun _ => .i32 (Tensor.ofFn (fun (_ : Fin 4) => (1 : Int32))).data) (4, true) 4
      rfl rfl h
  have _ := h
  trivial

/-- `n` integers that no compiled code reads (`HostInts.elems`): `7`, then zeros. -/
def elemsInts (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] (n : Nat) : AnyBuf R .int :=
  .ints (.host (.elems n fun j => if j == 0 then 7 else 0)) [n] ⟨0, 7⟩
    (fun j => by
      show (0 : Int) ≤ (if j < n then (if j == 0 then 7 else 0) else 0) ∧
        (if j < n then (if j == 0 then 7 else 0) else 0) ≤ 7
      split <;> (try split) <;> decide)
    (by decide)

/-- An `int` buffer stored as unsigned 32-bit integers: the semantics reads `0` to `2^32 - 1`. -/
def unsignedAsInt (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] (xs : Array UInt32) : AnyBuf R .int :=
  let b : Buffer UInt32 := Buffer.ofArray xs
  .ints (.host (.u32 b)) [xs.size] ⟨0, 4294967295⟩
    (fun j => by
      show (0 : Int) ≤ HostInts.get (.u32 b) j ∧ HostInts.get (.u32 b) j ≤ 4294967295
      simp only [HostInts.get]
      split
      · have := (b.get j ‹_›).toNat_lt; omega
      · decide)
    (by decide)

/-- An `int` buffer stored as unsigned 64-bit integers: the semantics reads `0` to `2^64 - 1`. -/
def unsigned64AsInt (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] (xs : Array UInt64) : AnyBuf R .int :=
  let b : Buffer UInt64 := Buffer.ofArray xs
  .ints (.host (.u64 b)) [xs.size] ⟨0, 18446744073709551615⟩
    (fun j => by
      show (0 : Int) ≤ HostInts.get (.u64 b) j ∧ HostInts.get (.u64 b) j ≤ 18446744073709551615
      simp only [HostInts.get]
      split
      · have := (b.get j ‹_›).toNat_lt; omega
      · decide)
    (by decide)

/-- Unsigned values at the edges of the signed ranges. -/
def u32Edges : Array UInt32 := #[0, 1, 2147483647, 2147483648, 4294967295, 4294967294, 65536, 3000000000]
def u64Edges : Array UInt64 := #[0, 1, 9223372036854775807, 9223372036854775808, 18446744073709551615,
  4294967295, 4294967296, 12345678901234567890]

def tests : List Test := [
  mk here% "compiled-made-by-hand" Gaps.compiledProvenance
    "A Host.Compiled built by hand for the kernel copy, every field but the certificate: it does not elaborate \
    (Fields missing: cert). Before NumLean 689934b8 it did, and its launch returned the output untouched."
    (rejectedAtBuild "a Host.Compiled without a Host.Cert (#guard_msgs); a Host.Cert by Classical.choice \
      (#guard_msgs: not compiled); the certificate of the kernel copy for the calls of readInts (fail_if_success)"),
  mk here% "compiled-with-own-certificate" Gaps.compiledProvenance
    "The same Host.Compiled with a certificate of this package's own: an opaque constant implemented_by an unsafe \
    unsafeCast. NumLean's documented belief is that no program does this; the launch runs the forged code, which \
    returns the output untouched, against the copy of the specification."
    (assumes := some "a Host.Cert of the package's own implemented_by: the documented belief of NumLean")
    fun _ => do
    let x := marks p32 4
    let z : Tensor Float32 (Fin 4) := vec 4 fun _ => 0
    let c := forgedCompiled
    return compare32 (arr (c.k.evalTensorAt () (AnyBuf.ofTensor x, ()) [4] 0 z))
      (arr (c.runAt () (AnyBuf.ofTensor x, ()) [4] 0 z)) "copy of 4 values",
  mk here% "int-buffer/elements-vs-storage" Gaps.intBufferStorage
    "A buffer of integers whose elements are 1 and whose storage holds zeros no longer elaborates (AnyBuf.ints \
    takes the storage only); what is left, a storage of four zeros, is launched by readInts against the semantics."
    fun _ => do
    return cases [
      ("Float32", launch p32 readInts.host32 () (AnyBuf.ofInt32 (zerosI32 4), ()) [4] (vec 4 fun _ => 0)),
      ("Float64", launch p64 readInts.host64 () (AnyBuf.ofInt32 (zerosI32 4), ()) [4] (vec 4 fun _ => 0))],
  mk here% "int-buffer/unsigned" Gaps.intBufferStorage
    "A u32 buffer whose storage is not of u32 no longer elaborates (u32s carries the proof of its kind); a u32 \
    storage at the edges of the signed range, read by readU32, against the semantics." fun _ => do
    let t : Tensor UInt32 (Fin 8) := Tensor.ofFn fun i => u32Edges[i.val]!
    return cases [
      ("Float32", launch p32 readU32.host32 () (AnyBuf.ofUInt32 t, ()) [8] (vec 8 fun _ => 0)),
      ("Float64", launch p64 readU32.host64 () (AnyBuf.ofUInt32 t, ()) [8] (vec 8 fun _ => 0))],
  mk here% "int-buffer/longer-than-storage" Gaps.intBufferStorage
    "One stored integer read at a million positions: the length of the buffer is its storage's, so the launch \
    tests its bounds and reads zero beyond the one integer." fun _ => do
    let n := 1000000
    return launch p32 readInts.host32 () (AnyBuf.ofInt32 (Tensor.ofFn fun (_ : Fin 1) => (7 : Int32)), ()) [n]
      (vec n fun _ => 0),
  mk here% "int-buffer/gather-past-storage" Gaps.intBufferStorage
    "A gather x[idx[i]] over 64 positions through a buffer of one stored index: zero beyond it, then x at 0."
    fun _ => do
    let n := 64
    return launch p32 gather.host32 () (AnyBuf.ofInt32 (zerosI32 1), AnyBuf.ofTensor (marks p32 n), ()) [n]
      (vec n fun _ => 0),
  mk here% "int-buffer/elems" Gaps.intBufferStorage
    "A million integers that no compiled code reads (HostInts.elems): the launch must run the semantics." fun _ => do
    let n := 1000000
    return launch p32 readInts.host32 () (elemsInts Float32 n, ()) [n] (vec n fun _ => 0),
  mk here% "int-buffer/unsigned-storage-as-int" Gaps.intBufferStorage
    "An int buffer whose storage is unsigned 32-bit integers (IntStore.host (.u32 _), values up to 2^32 - 1), read \
    by readInts: the host text reads int as signed 32-bit integers, so the launch must run the semantics." fun _ => do
    return cases [
      ("u32 Float32", launch p32 readInts.host32 () (unsignedAsInt Float32 u32Edges, ()) [8] (vec 8 fun _ => 0)),
      ("u32 Float64", launch p64 readInts.host64 () (unsignedAsInt Float u32Edges, ()) [8] (vec 8 fun _ => 0)),
      ("u64 Float64", launch p64 readInts.host64 () (unsigned64AsInt Float u64Edges, ()) [8] (vec 8 fun _ => 0))],
  mk here% "int-buffer/int64-storage" Gaps.intBufferStorage
    "An int buffer stored as 64-bit integers (AnyBuf.ofInt64, values past 2^31) read by readInts and by a gather." fun _ => do
    let t : Tensor Int64 (Fin 6) := Tensor.ofFn fun i =>
      #[(0 : Int64), -1, 2147483647, 2147483648, -2147483649, 9223372036854775807][i.val]!
    let g : Tensor Int64 (Fin 6) := Tensor.ofFn fun i => #[(0 : Int64), 5, 2, -1, 6, 4294967296][i.val]!
    return cases [
      ("readInts", launch p64 readInts.host64 () (AnyBuf.ofInt64 t, ()) [6] (vec 6 fun _ => 0)),
      ("gather", launch p32 gather.host32 () (AnyBuf.ofInt64 g, AnyBuf.ofTensor (marks p32 6), ()) [6]
        (vec 6 fun _ => 0))]]

end NumLeanNativeFalse.Forged
