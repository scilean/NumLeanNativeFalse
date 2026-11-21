import NumLeanNativeFalse.Gen

/-!
# Entry point `KernelLang.runW32`: random work-group programs

A work-group program is printed **for the numbers of its launch**: where the range analysis shows an index inside
its buffer the load is printed without its bounds test, and a condition that the ranges decide is printed as its
branch alone (`PCfg.inBounds`, `PCfg.decide?`). The analysis is proved sound; that the printer asks it about the
right program point with the right ranges is not, and a mistake there is a read outside a buffer.

The programs here are one step each: random float-free statements over private variables (`Gen`), then one store
`out[4 * group + lid] := value`. Every work item stores once, to its own place.
-/

namespace NumLeanNativeFalse.WorkGroupRandom

open KernelLang NumLean NumLeanNativeFalse.Gen

/-- The kernel's signature: two `int` parameters and a `bool`; three buffers; one output. -/
abbrev WSig : Sig := { params := [.int, .int, .bool], bufs := [.real, .int, .real], outs := [.real] }

/-- The signature of the code of a work item of a group with one axis: the local index, the group index, the index
of the group along the axis, then the kernel's parameters. -/
abbrev WS : Sig := wsig { WSig with params := counters 1 ++ WSig.params } [] 0

/-- The place of a work item in the output: `4 * group + lid`. -/
def place {Γ : List Ty} : Expr WS Γ .int :=
  .ibin .add (.ibin .mul (.param (.there .here)) (.litInt 4)) (.param .here)

def WSVars : Vars WS :=
  { p0 := .there (.there (.there .here)), p1 := .there (.there (.there (.there .here))),
    pb := .there (.there (.there (.there (.there .here)))),
    b0 := .here, bi := .there .here, b2 := .there (.there .here), gid := place }

/-- A program: four private variables, random statements, one store to the work item's own place. -/
def gProgram (s : UInt64) : WKernel :=
  let V := WSVars
  let e0 := gAssignInt V [.int] 2 false (sub s 1)
  let e1 := gReal V [.int, .int] 2 (sub s 2)
  let e2 := gAssignInt V [.real, .int, .int] 2 false (sub s 3)
  let e3 := gBool V [.int, .real, .int, .int] 2 (sub s 4)
  let Γ : List Ty := [.bool, .int, .real, .int, .int]
  { sig := WSig, shared := [], ssize := [], laxes := [4]
    body := .letMut e0 (.letMut e1 (.letMut e2 (.letMut e3
      (.step (.seq (gSeq V Γ 3 0 (sub s 5)) (.store (.here : Var WS.outs .real) place (gReal V Γ 3 (sub s 6)))))))) }

def randomPrograms (seed0 count : Nat) : IO Outcome := do
  let groups := 10
  let m := 4 * groups
  let x := marks 29 1
  let y := marks 53 1000
  let initH : Float32^[m] := Tensor.ofFn fun i => Float32.ofNat (7000 + i.val)
  let mut ran := 0
  let mut slow := 0
  for c in [0:count] do
    let seed := seed0 + c
    let k := gProgram seed.toUInt64
    let t := tbuf 37 seed
    for (p, q) in paramSets, flag in [true, false, true, false, false, true, true, false, true, false, true, false] do
      let params : Env Float32 WSig.params := (p, (q, (flag, ())))
      let paramsD : Env (CL Float32) WSig.params := (p, (q, (flag, ())))
      let ins : Ins Float32 WSig.bufs := (v32 x, (AnyBuf.ofInt32 t, (v32 y, ())))
      let insD : Ins (CL Float32) WSig.bufs := insToDev32 WSig.bufs ins
      match k.launchWidth paramsD insD [groups] m with
      | none => slow := slow + 1
      | some _ =>
        ran := ran + 1
        let h : Float32^[m] := k.run params ins [groups] initH sorry
        let d : (CL Float32)^[m] := k.run paramsD insD [groups] (dev32 initH) sorry
        if let .refuted wit := compare32 h.data.toArray (arr32 d) then
          return .refuted s!"random work-group program {seed} with p={p} q={q} flag={flag}: {wit}"
  return .holds s!"programs {seed0} to {seed0 + count - 1}: {ran} launches compared, {slow} without a machine width (not launched)"

def tests (seed fuzz : Nat) : List Test :=
  let chunk := 50
  (List.range ((fuzz + chunk - 1) / chunk)).map fun c =>
    { name := s!"runW32/random-programs/{seed + c * chunk}", loc := here%, target := target% KernelLang.runW32,
      breaks := some (theorem% KernelLang.WKernelOps.run_eq), layer := .plumbing, gap := Gaps.printedWorkGroup
      doc := s!"Generates {min chunk (fuzz - c * chunk)} random work-group programs from seed {seed + c * chunk} and checks the GPU against plain Lean. For these programs NumLean removes array bounds checks from the generated code wherever its analysis says an index is always in range; a mistake there would read outside an array."
      assumes := some "the independence of the launch (every work item stores once, to out[4 * group + lid]; not proved here)"
      run := randomPrograms (seed + c * chunk) (min chunk (fuzz - c * chunk)) }

end NumLeanNativeFalse.WorkGroupRandom
