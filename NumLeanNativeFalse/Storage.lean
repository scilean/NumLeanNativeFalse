import NumLeanNativeFalse.Util
import NumLean.Interface.ArrayTypeLemmas

/-!
# Storage: bytes, element sizes, machine words

NumLean stores scalars as bytes (`Buffer`, `ByteRepr`) and addresses storage with machine words (`USize`). The
run-time bodies here are C (`Storage/Internal/Native.lean`) or `unsafe` Lean, each sound under an assumption
stated in its docstring. The assumptions are about NumLean's own storage; the classes `ByteRepr` and
`ArrayType` are open, and a lawful instance of a user can break them. No floating-point arithmetic is involved:
every refutation here is layer 0. Since NumLean `515d99fe` the element size has a law and `writeFlat` tests its
range (their tests now check that); the bytes of a NaN and `fitsWord` are documented beliefs, and their tests show
where they end.

Each test computes the logical body with a plain copy of it (ordinary Lean, compiled as written) and compares.
-/

namespace NumLeanNativeFalse.Storage

open NumLean

/-! ### Bytes of a NaN -/

/-- **The logical body of `Bytes.writeFloat`** read back: `writeLE` of `x.toBits` (core's `toBits`, one NaN for
every NaN), read by `readLE`. -/
def bytes8 : ByteArray := ⟨Array.replicate 8 0⟩
def bytes4 : ByteArray := ⟨Array.replicate 4 0⟩
theorem size_bytes8 : bytes8.size = 8 := rfl
theorem size_bytes4 : bytes4.size = 4 := rfl

def specBytes64 (x : Float) : Nat :=
  (UInt64.ofNat (Bytes.readLE (Bytes.writeLE bytes8 0 8 x.toBits.toNat (by rw [size_bytes8])) 0 8
    (by rw [Bytes.size_writeLE, size_bytes8]))).toNat

/-- The same through the compiled `Bytes.writeFloat` (a `memcpy` of the double) and `Bytes.readUInt64`. -/
def compiledBytes64 (x : Float) : Nat :=
  (Bytes.readUInt64 (Bytes.writeFloat bytes8 0 x (by rw [size_bytes8])) 0
    (by rw [Bytes.writeFloat, Bytes.size_writeLE, size_bytes8])).toNat

def specBytes32 (x : Float32) : Nat :=
  (UInt32.ofNat (Bytes.readLE (Bytes.writeLE bytes4 0 4 x.toBits.toNat (by rw [size_bytes4])) 0 4
    (by rw [Bytes.size_writeLE, size_bytes4]))).toNat

def compiledBytes32 (x : Float32) : Nat :=
  (Bytes.readUInt32 (Bytes.writeFloat32 bytes4 0 x (by rw [size_bytes4])) 0
    (by rw [Bytes.writeFloat32, Bytes.size_writeLE, size_bytes4])).toNat

/-- A NaN with the sign bit set: core's NaN (from `ofBits`, which gives the canonical one), negated at run time. -/
@[noinline] def negNaN64 (u : Unit) : Float := -(Float.ofBits (0x7ff8000000000000 + (if u == () then 0 else 1)))
@[noinline] def negNaN32 (u : Unit) : Float32 := -(Float32.ofBits (0x7fc00000 + (if u == () then 0 else 1)))

/-! ### An element size that is not the size -/

/-- A byte. -/
structure B where
  v : UInt8
  deriving DecidableEq, Repr, Inhabited

/-- **A `ByteRepr` of `B` with `nUSize := 0`** no longer elaborates: `nUSize`, the element size that the compiled
reads of `Buffer` multiply by, has the law `nUSize_eq` (NumLean `515d99fe`). -/
example : True := by
  fail_if_success
    have : ByteRepr B 1 := { ByteRepr.ofEquiv B.v B.mk (fun _ => rfl) with nUSize := 0 }
  trivial

/-- The lawful `ByteRepr` of `B` (the positive control of the example above: the same without `nUSize := 0`). -/
instance instByteReprB : ByteRepr B 1 := ByteRepr.ofEquiv B.v B.mk (fun _ => rfl)

def twoBytes : Buffer B := Buffer.ofArray #[⟨1⟩, ⟨2⟩]

/-! ### A storage that is not in memory -/

/-- **An `ArrayType` from an equivalence with `Array`**: every operation through the array, every law from the
round trip, and `size` given with its proof (so it need not build the array). -/
@[reducible] def arrayTypeOfEquiv {Ks K : Type} (toA : Ks → Array K) (ofA : Array K → Ks)
    (to_of : ∀ a, toA (ofA a) = a) (of_to : ∀ xs, ofA (toA xs) = xs) (size : Ks → Nat)
    (size_eq : ∀ xs, size xs = (toA xs).size) : ArrayType Ks K where
  toArray := toA
  ofArray := ofA
  toArray_ofArray := to_of
  ofArray_toArray := of_to
  size := size
  size_eq := size_eq
  get xs i h := (toA xs)[i]'(by rw [← size_eq]; exact h)
  get_eq _ _ _ := rfl
  uget xs i h := (toA xs)[i.toNat]'(by rw [← size_eq]; exact h)
  uget_eq _ _ _ := rfl
  set xs i x h := ofA ((toA xs).set i x (by rw [← size_eq]; exact h))
  toArray_set _ _ _ _ := to_of _
  uset xs i x h := ofA ((toA xs).set i.toNat x (by rw [← size_eq]; exact h))
  uset_eq _ _ _ _ := rfl
  push xs x := ofA ((toA xs).push x)
  toArray_push _ _ := to_of _
  pop xs := ofA (toA xs).pop
  toArray_pop _ := to_of _
  append xs ys := ofA (toA xs ++ toA ys)
  toArray_append _ _ := to_of _
  swap xs i j hi hj := ofA ((toA xs).swap i j (by rw [← size_eq]; exact hi) (by rw [← size_eq]; exact hj))
  toArray_swap _ _ _ _ _ := to_of _
  replicate m x := ofA (Array.replicate m x)
  toArray_replicate _ _ := to_of _
  emptyWithCapacity _ := ofA #[]
  toArray_emptyWithCapacity _ := to_of _
  copyRange src srcOff dst dstOff len _ _ :=
    ofA ((toA dst).extract 0 dstOff ++ (toA src).extract srcOff (srcOff + len) ++ (toA dst).extract (dstOff + len) (size dst))
  toArray_copyRange _ _ _ _ _ _ _ := to_of _
  ofFn m f := ofA (Array.ofFn f)
  toArray_ofFn _ _ := to_of _
  toArray_ofFnBlocks_size := by intros; simp [to_of]
  getElem_toArray_ofFnBlocks _ _ _ f g i j := by
    simp only [to_of, Array.getElem_ofFn]; exact ArrayType.flatten_block_index f g i j

/-- **A lazy array of units**: the number `n` is the array of `n` units. Lawful; it holds any length without
memory. -/
instance instArrayTypeLazy : ArrayType Nat Unit :=
  arrayTypeOfEquiv (fun n => Array.replicate n ()) Array.size
    (fun a => by ext i h₁ h₂; simp)
    (fun n => by simp) id (fun n => by simp)

/-! ### A block written past its function -/

/-- **The logical body of `HasFlatRepr.writeFlat`**, copied: positions with `j ≥ n` are skipped. -/
def writeFlatSpec {Ks K : Type} [ArrayType Ks K] {n : Nat} (g : Fin n → K) (ks : Ks) (off : Nat) : Nat → Ks
  | 0 => ks
  | j + 1 =>
    let ks' := writeFlatSpec g ks off j
    if h : j < n ∧ off + j < ArrayType.size ks' then ArrayType.set ks' (off + j) (g ⟨j, h.1⟩) h.2 else ks'

/-- The function of the block: its argument's value, plus 5. At run time it is also called past its domain. -/
def g1 (i : Fin 1) : Float := Float.ofNat i.val + 5

def mk (loc name : String) (gap : Gap) (target : Target) (breaks : Lean.Name) (doc : String) (run : Unit → IO Outcome)
    (certified : Option String := none) : Test :=
  { name := s!"storage/{name}", target, breaks := some breaks, layer := .plumbing, gap, doc, run, loc,
    certified }

def natOutcome (spec compiled : Nat) (what : String) : Outcome :=
  if spec == compiled then .holds what else .refuted s!"{what}: specification {hex spec}, compiled {hex compiled}"

def tests : List Test := [
  mk here% "nan-bytes/float64" Gaps.floatBytes (target% Bytes.writeFloat) ``Bytes.writeFloat
    "A NaN with the sign bit set (core's NaN, negated at run time) written by Bytes.writeFloat and read back by \
    Bytes.readUInt64. Logically the write is of x.toBits, and core's toBits gives one NaN for every NaN; the \
    compiled write is a memcpy of the double, so the sign and the payload get through."
    (certified := some "Certified.NaNBytes") fun _ => do
    let x := negNaN64 ()
    return natOutcome (specBytes64 x) (compiledBytes64 x) "the 8 bytes",
  mk here% "nan-bytes/float32" Gaps.floatBytes (target% Bytes.writeFloat32) ``Bytes.writeFloat32
    "The same for Float32: Bytes.writeFloat32 of a negated NaN, read back by Bytes.readUInt32." fun _ => do
    let x := negNaN32 ()
    return natOutcome (specBytes32 x) (compiledBytes32 x) "the 4 bytes",
  mk here% "element-size-field" Gaps.elementSize (target% Buffer.getD) ``Buffer.getD
    "A ByteRepr of a one-byte structure whose nUSize (the element size the compiled reads multiply by) is 0 no \
    longer elaborates (the law nUSize_eq, NumLean 515d99fe); the lawful one, a Buffer of the bytes 1 and 2 read \
    by getD at 1 and 2." fun _ => do
    let r := twoBytes.getD 1 ⟨0⟩
    let r2 := twoBytes.getD 2 ⟨9⟩
    return if r.v.toNat == 2 && r2.v.toNat == 9 then .holds "rejected when the package is built: nUSize := 0 \
      (fail_if_success); getD 1 = 2, getD 2 = default"
      else .refuted s!"getD 1 = {r.v.toNat}, getD 2 = {r2.v.toNat}",
  mk here% "element-size-field/get" Gaps.elementSize (target% Buffer.getD) ``Buffer.getD
    "The lawful Buffer of the bytes 1 and 2 read by get! at 1: the compiled read is at the byte offset 1 * nUSize." fun _ => do
    let r := twoBytes.get! 1
    return natOutcome 2 r.v.toNat "get! 1",
  mk here% "lazy-storage/fits-word" Gaps.storageInMemory (target% fitsWord) ``lt_usize_size_half_of_fitsWord
    "A lawful ArrayType whose storage is a number n standing for n units: no memory. fitsWord, logically \
    size < USize.size / 2 and at run time the constant true (a storage in memory is smaller), at n = 2^64."
    (certified := some "Certified.FitsWord") fun _ => do
    let n : Nat := 2 ^ 64
    let spec := decide (ArrayType.size (K := Unit) n < USize.size / 2)
    let got := fitsWord (K := Unit) n
    return if spec == got then .holds "fitsWord 2^64" else .refuted s!"fitsWord 2^64: specification {spec}, compiled {got}",
  mk here% "write-flat-past-function" Gaps.writeFlatRange (target% HasFlatRepr.writeFlat) ``HasFlatRepr.writeFlat
    "HasFlatRepr.writeFlat of a block function on Fin 1 into an Array of three zeros, asked for two positions: \
    logically the position past the function is skipped. Before NumLean 515d99fe the compiled loop called the \
    function there (at a Fin 1 whose value is 1) and stored the result; now it tests its range." fun _ => do
    let ks : Array Float := #[0, 0, 0]
    return compare64 (writeFlatSpec g1 ks 0 2) (HasFlatRepr.writeFlat g1 ks 0 2) "three entries"]

end NumLeanNativeFalse.Storage
