import NumLeanNativeFalse.Gen

/-!
# Target: `KernelLang.runS32`, which is `StoreKernel.run` on device tensors of `CL Float32`

* **Logical body**: `k.evalTensor params ins n init`, the stores of the work items in order, from `init`.
* **Run-time body** (`runS32Impl`): the printed kernel stores directly into the buffer of `init`, in one launch.
* **Theorem a difference refutes**: `StoreKernelOps.run_eq` at `CL Float32`, which holds by `rfl`.

`StoreKernel.launchWidth` falls back on the interval analysis `StoreKernel.intWidth`, which has no soundness
proof; the random store kernels are aimed at it.
-/

namespace NumLeanNativeFalse.RunS32

open KernelLang NumLean NumLeanNativeFalse.Gen

def mk (loc name : String) (layer : Layer) (gap : Gap) (doc : String) (run : IO Outcome) (assumes : Option String := none) : Test :=
  { name := s!"runS32/{name}", target := target% KernelLang.runS32,
    breaks := some (theorem% KernelLang.StoreKernelOps.run_eq), layer, gap, doc, assumes, run, loc }

/-- The kernel's own signature: with the slot and the destination in front, the signature of the bodies is `FS`. -/
abbrev SS : Sig := { params := [.bool], bufs := [.real, .int, .real] }

example : ssig SS = FS := rfl

/-- Independence is decidable: the destinations inside the output are a list of integers. -/
def indep? {R Rs : Type} [ROps R] {Rt : {r : Tensor.Rank} → Tensor.Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] (k : StoreKernel) (params : Env R k.sig.params)
    (bufs : Bufs R k.sig.bufs) (n : Grid) (m : Nat) : Decidable (k.Independent params bufs n m) := by
  unfold StoreKernel.Independent Stores.Independent
  infer_instance

def gStore (s : UInt64) : StoreKernel :=
  let c : Int := 1 + ch s 0 3
  let count : Body FS [] .int := match ch s 1 3 with
    | 0 => .ret (.litInt c)
    | 1 => .ret (.ibin .min (.ibin .max (gInt FSVars [] 2 (sub s 1)) (.litInt 0)) (.litInt c))
    | _ => .letMut (gAssignInt FSVars [] 2 true (sub s 2)) (.ret (.ibin .min (.ibin .max (.var .here) (.litInt 0)) (.litInt c)))
  let base {Γ : List Ty} : Expr FS Γ .int := .ibin .add (.ibin .mul .gid (.litInt c)) (.param .here)
  let pos {Γ : List Ty} (off : Expr FS Γ .int) : Expr FS Γ .int :=
    if ch s 2 4 == 0 then .ibin .sub off base else .ibin .add base off
  let dest : Body FS [] .int := match ch s 3 5 with
    | 0 => .ret (pos (.litInt (oneOf s 4 0 [0, 3, -2, 20, 100])))
    | 1 => .ret (pos (.ibin .mul (.len (.here : Var FS.bufs .real)) (.litInt (oneOf s 4 0 [0, 1, 2, -1]))))
    | 2 => .ret (pos (gInt FSVars [] 1 (sub s 5)))
    | 3 => .letMut (gInt FSVars [] 2 (sub s 5)) (.ret (pos (clamp FSVars (sub s 6) (.var .here))))
    | _ => .letMut (gAssignInt FSVars [] 2 true (sub s 5)) (.seq (gSeq FSVars [.int] 1 0 (sub s 6)) (.ret (pos (clamp FSVars (sub s 7) (.var .here)))))
  { sig := SS, count := count, dest := dest, val := (gKernel (sub s 8)).body }

/-- Random store kernels: at most 3 slots, the destination `gid * c + slot` plus a random offset (or mirrored), a
random value. A launch runs only when `StoreKernel.Independent` holds on the host tensors, by its `Decidable`
instance. On the device tensors it is assumed while searching (deciding it there computes every value with device
scalars) and decided when a difference is found. -/
def randomStores (seed0 count : Nat) : IO Outcome := do
  let n := 41
  let m := 150
  let x := marks 29 1
  let y := marks 53 1000
  let initH : Float32^[m] := Tensor.ofFn fun i => Float32.ofNat (5000 + i.val)
  let mut ran := 0
  let mut slow := 0
  let mut dep := 0
  for c in [0:count] do
    let seed := seed0 + c
    let k := gStore seed.toUInt64
    let t := tbuf 37 seed
    for flag in [true, false] do
      let ins : Ins Float32 SS.bufs := (v32 x, (AnyBuf.ofInt32 t, (v32 y, ())))
      let insD : Ins (CL Float32) SS.bufs := insToDev32 SS.bufs ins
      let params : Env Float32 SS.params := (flag, ())
      let paramsD : Env (CL Float32) SS.params := (flag, ())
      match indep? k params (Ins.views k.sig.bufs ins) (n : Nat) m with
      | .isFalse _ => dep := dep + 1
      | .isTrue hh =>
        match k.launchWidth paramsD insD (n : Nat) m with
        | none => slow := slow + 1
        | some w =>
          have hd : k.Independent paramsD (Ins.views k.sig.bufs insD) (n : Nat) m := sorry
          ran := ran + 1
          let h : Float32^[m] := k.run params ins (n : Nat) initH hh
          let d : (CL Float32)^[m] := k.run paramsD insD (n : Nat) (dev32 initH) hd
          if let .refuted wit := compare32 h.data.toArray (arr32 d) then
            let cert := match indep? k paramsD (Ins.views k.sig.bufs insD) (n : Nat) m with
              | .isTrue _ => "independence decided on the device tensors: this is a proof of False"
              | .isFalse _ => "NOT independent on the device tensors"
            return .refuted s!"random store kernel {seed} with flag={flag} ({cert}): {wit}\n{k.toOpenCL .f32 w (Ins.istore SS.bufs insD)}"
  return .holds s!"store kernels {seed0} to {seed0 + count - 1}: {ran} launches compared, {slow} without a machine width, {dep} not independent (not launched)"

def tests (seed fuzz : Nat) : List Test :=
  let chunk := 50
  (List.range ((fuzz + chunk - 1) / chunk)).map fun c =>
    mk here% s!"random-stores/{seed + c * chunk}" .plumbing Gaps.printedStore
      s!"Generates {min chunk (fuzz - c * chunk)} random scatter kernels from seed {seed + c * chunk}: every work item writes values to computed positions of the output. Checks the GPU against plain Lean, for the cases where no two items write to the same place."
      (randomStores (seed + c * chunk) (min chunk (fuzz - c * chunk)))
      (assumes := some "independence on the device tensors while searching (decided on the host tensors; decided on the device when a difference is found)")

end NumLeanNativeFalse.RunS32
