import NumLeanNativeFalse.Util
import NumLeanNativeFalse.Kernels

/-!
# What a launch is handed: a compiled kernel and buffers that are not what they say

`Host.Compiled.store` runs the C on what it is given. Two things it is given are believed, not checked:

* the value of `Host.Compiled`, whose calls `call32`, `call64` are believed to be the C of its kernel
  (gap `compiled-provenance`);
* the buffers of integers, whose elements (what the semantics reads), storage (what the C reads) and length
  are independent fields of `AnyBuf.ints`, `u32s`, `u64s` (gap `int-buffer-storage`).

No floating-point arithmetic is involved: every refutation here is layer 0, on every machine.
-/

namespace NumLeanNativeFalse.Forged

open NumLean NumLean.KernelLang NumLean.Tensor Kernels

def mk (loc name : String) (gap : Gap) (doc : String) (run : Unit → IO Outcome) (certified : Option String := none) : Test :=
  { name := s!"forged/{name}", target := target% KernelLang.Host.Compiled.store,
    breaks := some (theorem% KernelLang.Host.Compiled.Lemmas.runAt_eq), layer := .plumbing, gap, doc, run, loc,
    certified }

/-! ### A compiled kernel that is not the C of its kernel -/

/-- **A `Host.Compiled` made by hand**: the kernel `copy`, its plan and its test as the attribute makes them,
and for the compiled code a function that returns the output buffer it is given. Every field is public, and
every proof field is `rfl`. -/
def forgedCompiled (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [ROps R] [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] : Host.Compiled R where
  k := copy.toKernel
  plan := fun _ => Host.Plan.of copy.toKernel
  plan_eq := rfl
  lit := Host.Plan.of copy.toKernel
  litOK := fun _ => (Host.Plan.of copy.toKernel).same (Host.Plan.of copy.toKernel)
  litOK_eq := rfl
  test0 := fun params ins gdims m => (Host.Plan.of copy.toKernel).test copy.toKernel params ins gdims 0 m
  test0_eq := fun _ _ _ _ => rfl
  call32 := fun out _ _ _ _ _ _ _ => out
  call64 := fun out _ _ _ _ _ _ _ => out

/-! ### Buffers of integers -/

def zerosI32 (n : Nat) : Tensor Int32 (Fin n) := Tensor.ofFn fun _ => 0
def zerosU32 (n : Nat) : Tensor UInt32 (Fin n) := Tensor.ofFn fun _ => 0
def zerosU64 (n : Nat) : Tensor UInt64 (Fin n) := Tensor.ofFn fun _ => 0

/-- Four integers that are `1` for the semantics and `0` in the storage the C reads. -/
def forgedInts (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [ROps R] [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] : AnyBuf R .int :=
  .ints 4 [4] (fun _ => 1) (.i32 (zerosI32 4).data) ⟨0, 1⟩ (fun _ => by decide) (by decide)

/-- The same for unsigned 32-bit integers: `u32s` asks for no proof at all. -/
def forgedU32 (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [ROps R] [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] : AnyBuf R (.uint false) :=
  .u32s 4 [4] (fun _ => 1) (.u32 (zerosU32 4).data)

/-- `n` integers for the semantics (`7`, then zeros), one stored. -/
def longInts (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [ROps R] [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] (n : Nat) : AnyBuf R .int :=
  .ints n [n] (fun j => if j == 0 then 7 else 0) (.i32 (Tensor.ofFn fun _ => (7 : Int32) : Tensor Int32 (Fin 1)).data)
    ⟨0, 7⟩ (fun j => by split <;> decide) (by decide)

def tests : List Test := [
  mk here% "compiled-made-by-hand" Gaps.compiledProvenance
    "A Host.Compiled built by hand for the kernel copy, with every proof field rfl and, for its compiled code, a \
    function that returns the output untouched. The launch runs that function; the specification copies the input."
    (certified := some "Certified.ForgedCompiled") fun _ => do
    let x := marks p32 4
    let z : Tensor Float32 (Fin 4) := vec 4 fun _ => 0
    let c := forgedCompiled Float32
    return compare32 (arr (c.k.evalTensorAt () (AnyBuf.ofTensor x, ()) [4] 0 z)) (arr (c.runAt () (AnyBuf.ofTensor x, ()) [4] 0 z))
      "copy of 4 values",
  mk here% "int-buffer/elements-vs-storage" Gaps.intBufferStorage
    "A buffer of four 32-bit integers whose elements are 1 and whose storage holds zeros; the kernel returns what it \
    reads. The semantics reads the elements, the C the storage. Both precisions."
    (certified := some "Certified.ForgedIntBuffer") fun _ => do
    return cases [
      ("Float32", launch p32 readInts.host32 () (forgedInts Float32, ()) [4] (vec 4 fun _ => 0)),
      ("Float64", launch p64 readInts.host64 () (forgedInts Float, ()) [4] (vec 4 fun _ => 0))],
  mk here% "int-buffer/unsigned" Gaps.intBufferStorage
    "The same with a buffer of unsigned 32-bit integers (AnyBuf.u32s), which asks for no proof at all." fun _ => do
    return cases [
      ("Float32", launch p32 readU32.host32 () (forgedU32 Float32, ()) [4] (vec 4 fun _ => 0)),
      ("Float64", launch p64 readU32.host64 () (forgedU32 Float, ()) [4] (vec 4 fun _ => 0))],
  mk here% "int-buffer/longer-than-storage" Gaps.intBufferStorage
    "A buffer of integers that says it has a million elements and stores one. The bounds analysis believes the \
    length, so the C runs without bounds tests and reads 4 MB past the end of the storage: what it finds there is \
    not deterministic, and it may crash." fun _ => do
    let n := 1000000
    return launch p32 readInts.host32 () (longInts Float32 n, ()) [n] (vec n fun _ => 0),
  mk here% "int-buffer/gather-past-storage" Gaps.intBufferStorage
    "A gather x[idx[i]] through a buffer of integers that says it has 64 elements (all 0) and stores 1: the C reads \
    indices from past the storage and then loads x at them." fun _ => do
    let n := 64
    let idx : AnyBuf Float32 .int :=
      .ints n [n] (fun _ => 0) (.i32 (zerosI32 1).data) ⟨0, 0⟩ (fun _ => by decide) (by decide)
    return launch p32 gather.host32 () (idx, AnyBuf.ofTensor (marks p32 n), ()) [n] (vec n fun _ => 0)]

end NumLeanNativeFalse.Forged
