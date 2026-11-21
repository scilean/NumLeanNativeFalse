import NumLeanNativeFalse.Gaps

/-! # Data for the tests: buffers, transfers, a launch on the host and on the device -/

namespace NumLeanNativeFalse

open KernelLang NumLean

def v32 (a : Array Float32) : AnyBuf Float32 .real :=
  AnyBuf.ofTensor (Tensor.ofFn fun i : Fin a.size => a[i] : Float32^[a.size])

/-- The inputs on the device. -/
def insToDev32 : (Γ : List Ty) → Ins Float32 Γ → Ins (CL Float32) Γ
  | [], _ => ()
  | _ :: Γ, (b, rest) =>
    (match b with
      | .scalar d x => .scalar d (Tensor.ofHost x)
      | .array d x => .array d (Tensor.ofHost x)
      | .ints m d g st r h z => .ints m d g st r h z
      | .u32s m d g st => .u32s m d g st
      | .u64s m d g st => .u64s m d g st, insToDev32 Γ rest)

/-- The scalars of an output, row-major. -/
def outArr32 {n : Nat} : (τ : Ty) → OutT (Fin n) Float32 τ → Array Float32
  | .real, x => x.data.toArray
  | .arr _, x => x.data.toArray
  | _, _ => #[]

def outArrDev32 {n : Nat} : (τ : Ty) → OutT (Fin n) (CL Float32) τ → Array Float32
  | .real, x => (Tensor.toHost x : Float32^[n]).data.toArray
  | .arr s, x => (Tensor.toHost x : Tensor (NumLean.SmallTensor Float32 s) (Fin n)).data.toArray
  | _, _ => #[]

def widthName : Option IntW → String
  | some .i32 => "32-bit integers" | some .i64 => "64-bit integers" | none => "no machine width (the semantics runs)"

/-- **The comparison of a per-element kernel**: `Kernel.run` on host tensors (the interpreter of the semantics, in
safe Lean) against `Kernel.run` on device tensors (the printed kernel, one launch), over `Fin n`.

The theorem under test is about device tensors: `run = evalTensor` there. The host stands for `evalTensor` on
device tensors, which is right when every real operation of the kernel gives the same bits on both (that is the
`Layer` of the test). -/
def hostVsDevice {out : Ty} (k : Kernel out) (params : Env Float32 k.sig.params)
    (ins : Ins Float32 k.sig.bufs) (n : Nat) : IO Outcome := do
  let w := k.launchWidth (Env.toDevice k.sig.params params) (insToDev32 k.sig.bufs ins) n [n]
  let host := k.run params ins (Fin n)
  let dev := k.run (R := CL Float32) (Env.toDevice k.sig.params params) (insToDev32 k.sig.bufs ins) (Fin n)
  return compare32 (outArr32 out host) (outArrDev32 out dev) s!"n = {n}, {widthName w}"

/-- Markers: distinct small integers. -/
def marks (n : Nat) (off : Nat := 1) : Array Float32 := Array.ofFn fun (i : Fin n) => Float32.ofNat (i.val + off)

/-- A buffer of `m` vectors of 3 markers. -/
def vec3s (m : Nat) : AnyBuf Float32 (.vec 3) :=
  AnyBuf.ofTensorArr (Tensor.ofFn fun i : Fin m =>
    SmallTensor.ofFn1 fun (a : Fin 3) => Float32.ofNat (i.val * 3 + a.val + 1) : Tensor (SmallTensor Float32 h(3)) (Fin m))

def dev32 {m : Nat} (x : Float32^[m]) : (CL Float32)^[m] := Tensor.ofHost x
def arr32 {m : Nat} (x : (CL Float32)^[m]) : Array Float32 := (Tensor.toHost x : Float32^[m]).data.toArray

end NumLeanNativeFalse
