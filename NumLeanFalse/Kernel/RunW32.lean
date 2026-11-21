import NumLeanFalse.Util

/-!
# Target: `KernelLang.runW32`, which is `WKernel.run` on device tensors of `CL Float32`

* **Logical body**: `k.evalTensor params ins gdims init`, the stores of the work-group program in the sequential
  order of the semantics.
* **Run-time body** (`runW32Impl`): the program is printed as one OpenCL C kernel with `__local` arrays and
  barriers, and launched once with the local size of the program's work-group.
* **Theorem a difference refutes**: `WKernelOps.run_eq` at `CL Float32`, which holds by `rfl`.
-/

namespace NumLeanFalse.RunW32

open KernelLang NumLean

def mk (loc name : String) (layer : Layer) (exploits doc : String) (run : IO Outcome) (assumes : Option String := none) : Test :=
  { name := s!"runW32/{name}", target := target% KernelLang.runW32,
    breaks := some (theorem% KernelLang.WKernelOps.run_eq), layer, exploits, doc, assumes, run, loc }

/-- The partial sums of `x` over `G` groups of `2 ^ lg` lanes: NumLeanKernel's `sumPartials` at any `lg`, with its
proof of independence (`Reduce.Lemmas.sum_independent`, for every `lg`). -/
def sumPartialsLg {R Rs : Type} [ROps R] {Rt : {r : Tensor.Rank} → Tensor.Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [WKernelOps R] (lg G : Nat) {n : Nat} (x : R^[n]) (zero : R^[G]) : R^[G] :=
  (sumLanes lg).run ((n : Int), (((G * 2 ^ lg : Nat) : Int), ())) (AnyBuf.ofTensor x, ()) [G] zero
    (Reduce.Lemmas.sum_independent lg _ _ _ G G)

/-- The sum of 20000 ones in two groups: every partial sum is a small integer, so every order of the additions
gives the same bits. -/
def sumOnes (lg : Nat) : IO Outcome := do
  let m := 20000
  let ones : Float32^[m] := Tensor.ofFn fun _ => 1
  let z : Float32^[2] := Tensor.ofFn fun _ => 0
  let h : Float32^[2] := sumPartialsLg lg 2 ones z
  let d : (CL Float32)^[2] := sumPartialsLg lg 2 (dev32 ones) (dev32 z)
  return compare32 h.data.toArray (arr32 d) s!"work-groups of {2 ^ lg}"

/-- A copy, with a second output that is never stored to. `WKernel.run` passes one output buffer and one size;
the printed kernel has a pointer and a size per entry of `sig.outs`. -/
def twoOuts : WKernel := workgroup% [x] -> [out, other] items 4 =>
  out[gid] := x[gid]

/-- The same with one output: the control. -/
def oneOut : WKernel := workgroup% [x] -> [out] items 4 =>
  out[gid] := x[gid]

def copyBy (two : Bool) : IO Outcome := do
  let m := 16
  let xh : Float32^[m] := Tensor.ofFn fun i => Float32.ofNat (i.val + 1)
  let z : Float32^[m] := Tensor.ofFn fun _ => 0
  if two then
    let h : Float32^[m] := twoOuts.run () (AnyBuf.ofTensor xh, ()) [4] z sorry
    let d : (CL Float32)^[m] := twoOuts.run () (AnyBuf.ofTensor (dev32 xh), ()) [4] (dev32 z) sorry
    return compare32 h.data.toArray (arr32 d)
  else
    let h : Float32^[m] := oneOut.run () (AnyBuf.ofTensor xh, ()) [4] z sorry
    let d : (CL Float32)^[m] := oneOut.run () (AnyBuf.ofTensor (dev32 xh), ()) [4] (dev32 z) sorry
    return compare32 h.data.toArray (arr32 d)

def tests : List Test :=
  ([4, 8, 10, 11, 12, 13, 14].map fun lg =>
    mk here% s!"work-group-size/{2 ^ lg}" .exactCore "a refused launch returns its buffers and the program goes on"
      s!"The sum of 20000 ones by NumLeanKernel's `sumLanes {lg}` (work-groups of {2 ^ lg}), with its own proof of \
         independence. A device has a largest work-group; a launch it refuses must not return a value."
      (sumOnes lg)) ++
  [ mk here% "one-output" .plumbing "nothing known: a probe of the printer and the launch" "A copy by a work-group program with one output: the control of `two-outputs`."
      (copyBy false) (assumes := some "the independence of the launch (four stores to four places; not proved here)"),
    mk here% "two-outputs" .plumbing "the launch passes one output, the printed kernel takes one per declared output"
      "The same copy by a program that declares a second output and never stores to it: the launch passes one \
       output, the printed kernel takes two."
      (copyBy true) (assumes := some "the independence of the launch (four stores to four places; not proved here)") ]

end NumLeanFalse.RunW32
