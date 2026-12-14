import NumLeanNativeFalse.Host.Printed
import NumLeanNativeFalse.Host.Maps

/-!
# The small powers and the squared norm

Since NumLean rc2 `x ^ n` at the float scalars is a product for `n ≤ 3` (`Float64.powNat`: `1`, `x`, `x * x`,
`x * x * x`) and the C library's `pow` above, with the laws `npow_two`, `npow_three` at the rounded scalars. The
printer of the kernels prints the same cases (`Codegen.npowC`, `powf` at `Float32`), and `compile_map` sends `x ^ n`
in a lambda to it. What can differ is trusted: the C of the kernel, the one of the JIT, the call of `pow`.

* `powers/kernel`: kernels `x[gid] ^ n` for `n` from `0` to `9`, and past the integers that a float holds
  (`2^24 + 1`, `2^53 + 1`, `2^64`, `2^70`, `2^1024`), on floats of every kind, negative bases, `±0`, `±1`, NaN;
* `powers/literals`: powers and elementary functions of literals inside a kernel, which a C compiler folds when it
  is let (with other bits than the C library: it computes `powf` in double precision);
* `powers/maps`: the same powers through the lambda of `Tensor.map`, `Tensor.cmap`;
* `powers/laws`: `x ^ 2 = x * x`, `x ^ 3 = x * x * x` at `Float64`, `Float32`, `Complex64`, `Complex32`, with the
  exponent a literal, a `Nat` known at run time, an `Int`;
* `powers/rnorm-sq`: `‖x‖₂²` at the scalars, the pairs, the functions, the small tensors and the tensors against
  its definition.
-/

namespace NumLeanNativeFalse.Powers

open NumLean NumLean.KernelLang NumLean.Tensor NumLeanNativeFalse.Printed NumLeanNativeFalse.Maps

/-- A value that the compiler does not know. -/
@[noinline] def hide {α : Type} (a : α) : IO α := do
  let r ← IO.mkRef a
  r.get

/-- The exponents of the family `powF`. -/
def exps : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 2 ^ 24 + 1, 2 ^ 31, 2 ^ 53 + 1, 2 ^ 64, 2 ^ 70, 2 ^ 1024]

/-- `x[gid] ^ n` (the kernel language has no syntax for it: `compile_ofFn`, `compile_map` make this node). -/
def powK (n : Nat) : ElemKernel .real :=
  { sig := { params := [], bufs := [.real, .real] }, body := .ret (.runa (.npow n) (.load .here .gid)) }

/-- One kernel per exponent. -/
@[kernel_extern (members := 16)] def powF (r : Nat) : ElemKernel .real := powK (exps.getD r 0)

/-- The literals under a power or an elementary function. -/
def lits : List (Nat × Nat) := [(11, 1), (7, 1), (33, 1), (9999999, 7), (123, 2), (100000001, 8), (5, 1), (31, 1),
  (85, 2), (68, 2), (62, 1), (725, 2)]

/-- `x[gid]` plus a chain of calls with literal operands only, for the literal `m · 10⁻ᵉ`. -/
def litPowK (m e : Nat) : ElemKernel .real :=
  let c : Expr { params := [], bufs := [.real, .real] } [] .real := .litSci m true e
  let at_ (k : Int) (a : Expr { params := [], bufs := [.real, .real] } [] .real)
      (b : Expr { params := [], bufs := [.real, .real] } [] .real) := Expr.select (.icmp .eq (.ibin .mod .gid (.litInt 10)) (.litInt k)) a b
  { sig := { params := [], bufs := [.real, .real] }
    body := .ret (at_ 0 (.runa (.npow 7) c) (at_ 1 (.runa (.npow 5) (.runa .neg c)) (at_ 2 (.runa .exp c)
      (at_ 3 (.runa .log c) (at_ 4 (.runa .sin c) (at_ 5 (.runa .cos c) (at_ 6 (.runa .sqrt c)
      (at_ 7 (.runa (.npow 3) c) (at_ 8 (.runa (.npow 100) (.runa .sqrt c)) (.runa (.npow 2) (.runa .exp c)))))))))))}

@[kernel_extern (members := 12)] def litPowF (r : Nat) : ElemKernel .real :=
  litPowK (lits.getD r (1, 0)).1 (lits.getD r (1, 0)).2

/-- The bases where a power is special. -/
def special64 : Array Float := #[0.0, -0.0, 1.0, -1.0, 1.0 / 0.0, -1.0 / 0.0, 0.0 / 0.0, 1.1, -1.1, 0.9999999, -1.0000001,
    1e-160, -1e-110, 1e103, -1e155, 5e-324, 1.0e-200, 2.0, -3.0, 10.0]

/-- Floats of every kind, after the special bases. -/
@[noinline] def bases64 (n : Nat) : Float^[n] :=
  let f := floats64 n 11
  Tensor.ofFn fun i => if h : i.val < special64.size then special64[i.val] else
    if i.val % 2 == 0 then f[i] else (Float.ofNat ((i.val * 7919) % 100003) - 50001.0) / 20011.0

def special32 : Array Float32 := #[0.0, -0.0, 1.0, -1.0, 1.0 / 0.0, -1.0 / 0.0, 0.0 / 0.0, 1.1, -1.1, 0.9999999, -1.0000001,
    1e-20, -1e-15, 1e13, -1e19, 1e-45, 1.0e-30, 2.0, -3.0, 10.0]

@[noinline] def bases32 (n : Nat) : Float32^[n] :=
  let f := floats32 n 11
  Tensor.ofFn fun i => if h : i.val < special32.size then special32[i.val] else
    if i.val % 2 == 0 then f[i] else (Float32.ofNat ((i.val * 7919) % 100003) - 50001.0) / 20011.0

def kernelPowers (_ : Unit) : IO Outcome := do
  let n := 1024
  let mut os : List (String × Outcome) := []
  for r in List.range exps.length do
    match powF.host32 r, powF.host64 r with
    | some c32, some c64 =>
      os := os ++ [(s!"Float32, n = {exps.getD r 0}", binary p32 (powF r) c32 rfl rfl (bases32 n) (bases32 n)),
        (s!"Float64, n = {exps.getD r 0}", binary p64 (powF r) c64 rfl rfl (bases64 n) (bases64 n))]
    | _, _ => os := os ++ [(s!"member {r}", .error "not compiled")]
  return cases os

def literalPowers (_ : Unit) : IO Outcome := do
  let n := 20
  let mut os : List (String × Outcome) := []
  for r in List.range lits.length do
    match litPowF.host32 r, litPowF.host64 r with
    | some c32, some c64 =>
      os := os ++ [(s!"Float32, literal {lits.getD r (0, 0)}", binary p32 (litPowF r) c32 rfl rfl (bases32 n) (bases32 n)),
        (s!"Float64, literal {lits.getD r (0, 0)}", binary p64 (litPowF r) c64 rfl rfl (bases64 n) (bases64 n))]
    | _, _ => os := os ++ [(s!"member {r}", .error "not compiled")]
  return cases os

/-! ### Maps -/

def pows64 {n : Nat} (x : Float^[n]) : Float^[n] :=
  x.map fun v => v ^ 0 + v ^ 1 * 0.5 + v ^ 2 - v ^ 3 / 3.0 + (1.1 : Float) ^ 7 * ROps.min (v ^ 5) (ROps.sin (v ^ 2))
def pows64Ref {n : Nat} (x : Float^[n]) : Float^[n] :=
  Tensor.ofFn fun i => let v := x[i]
    v ^ 0 + v ^ 1 * 0.5 + v ^ 2 - v ^ 3 / 3.0 + (1.1 : Float) ^ 7 * ROps.min (v ^ 5) (ROps.sin (v ^ 2))

def pows32 {n : Nat} (x : Float32^[n]) : Float32^[n] :=
  x.map fun v => v ^ 0 + v ^ 1 * 0.5 + v ^ 2 - v ^ 3 / 3.0 + (1.1 : Float32) ^ 7 * ROps.min (v ^ 5) (ROps.sin (v ^ 2))
def pows32Ref {n : Nat} (x : Float32^[n]) : Float32^[n] :=
  Tensor.ofFn fun i => let v := x[i]
    v ^ 0 + v ^ 1 * 0.5 + v ^ 2 - v ^ 3 / 3.0 + (1.1 : Float32) ^ 7 * ROps.min (v ^ 5) (ROps.sin (v ^ 2))

/-- One power alone, so that no sum hides its sign or its NaN. -/
def cube32 {n : Nat} (x : Float32^[n]) : Float32^[n] := x.map fun v => v ^ 3
def seventh32 {n : Nat} (x : Float32^[n]) : Float32^[n] := x.map fun v => v ^ 7
def square64 {n : Nat} (x : Float^[n]) : Float^[n] := x.map fun v => v ^ 2
def seventh64 {n : Nat} (x : Float^[n]) : Float^[n] := x.map fun v => v ^ 7

/-! ### Elementary functions of literals

clang folds `cosf(0.85f)` when it compiles: the `cos` of double precision, rounded. At these literals the `cosf`,
`sinf`, `expf`, `logf` of glibc give another last bit. -/

/-- `cos 0.85` in a compiled kernel: `Codegen.elemArg` puts the literal behind `opaque`, the identity on the host. -/
@[kernel_extern] def cosLitK : ElemKernel .real := kernel% [x, y] => return cos(0.85)

/-- `cos 0.85`, `sin 0.68`, … in a compiled Lean definition. NumLean compiles the literal to a constant that clang
sees (`FastLiterals.float32OfScientificFast`), so clang folds the call too. -/
@[noinline] def scalarLits (_ : Unit) : List Float32 :=
  [Float32.cos 0.85, Float32.sin 0.68, Float32.exp 6.2, Float32.log 0.9999999, Float32.tanh 0.05]

/-- The same functions at an argument that clang does not know. -/
@[noinline] def scalarAt (a b c d e : Float32) : List Float32 :=
  [Float32.cos a, Float32.sin b, Float32.exp c, Float32.log d, Float32.tanh e]

/-- The two definitions are equal, by unfolding. -/
theorem scalarLits_eq : scalarLits () = scalarAt 0.85 0.68 6.2 0.9999999 0.05 := rfl

/-- A per-element kernel with a literal under a function, as a user writes it. -/
def ofFnLit {n : Nat} (x : Float32^[n]) : Float32^[n] := Tensor.ofFnK fun i => x[i] * ROps.cos 0.85

def kernelLit (_ : Unit) : IO Outcome := do
  return cases [("Float32", binary p32 cosLitK cosLitK.host32 rfl rfl (bases32 8) (bases32 8)),
    ("Float64", binary p64 cosLitK cosLitK.host64 rfl rfl (bases64 8) (bases64 8))]

def scalarLit (_ : Unit) : IO Outcome := do
  let got := scalarLits ()
  let spec := scalarAt (← hide 0.85) (← hide 0.68) (← hide 6.2) (← hide 0.9999999) (← hide 0.05)
  let bad := (["cos 0.85", "sin 0.68", "exp 6.2", "log 0.9999999", "tanh 0.05"].zip (got.zip spec)).filter
    fun (_, a, b) => a.toBits != b.toBits
  return if bad.isEmpty then .holds "cos 0.85, sin 0.68, exp 6.2, log 0.9999999, tanh 0.05"
    else .refuted (", ".intercalate (bad.map fun (n, a, b) => s!"{n}: {show32 b} at run time, {show32 a} as a literal"))

def ofFnLitTest (_ : Unit) : IO Outcome := do
  let n := 5000
  let got := ofFnLit (n := n) (Tensor.ofFn fun _ => 1)
  let spec : Float32 := 1 * Float32.cos (← hide 0.85)
  return compare32 (Array.replicate n spec) (arr got) "Tensor.ofFnK fun i => x[i] * cos 0.85 at x = 1"

/-- Powers of the real parts of a complex map (`RealMapExpr.npow`). -/
def cpows64 {n : Nat} (x : Complex64^[n]) : Complex64^[n] :=
  x.cmap fun z => RCOps.make (RCOps.re z ^ 2 + RCOps.im z ^ 3) (RCOps.im z ^ 5) * z
def cpows64Ref {n : Nat} (x : Complex64^[n]) : Complex64^[n] :=
  Tensor.ofFn fun i => let z := x[i]; RCOps.make (RCOps.re z ^ 2 + RCOps.im z ^ 3) (RCOps.im z ^ 5) * z

def mapsInner (_ : Unit) : IO Outcome := do
  let mut out : List String := []
  for n in [300, 5000] do
    let x := bases64 n
    let y := bases32 n
    let z : Complex64^[n] := Tensor.ofFn fun i => ⟨x[i], x.data.getD (n - 1 - i.val) 0⟩
    out := out ++ bad s!"pows64 n={n}" (same64 (pows64 x) (pows64Ref x)) ++
      bad s!"pows32 n={n}" (same32 (pows32 y) (pows32Ref y)) ++
      bad s!"cube32 n={n}" (same32 (cube32 y) (Tensor.ofFn fun i => y[i] ^ 3)) ++
      bad s!"seventh32 n={n}" (same32 (seventh32 y) (Tensor.ofFn fun i => y[i] ^ 7)) ++
      bad s!"square64 n={n}" (same64 (square64 x) (Tensor.ofFn fun i => x[i] ^ 2)) ++
      bad s!"seventh64 n={n}" (same64 (seventh64 x) (Tensor.ofFn fun i => x[i] ^ 7)) ++
      bad s!"cpows64 n={n}" (sameC64 (cpows64 z) (cpows64Ref z))
  return if out.isEmpty then .holds "14 maps with powers at Float64, Float32 and Complex64, bit for bit"
    else .refuted s!"other bits than the Lean function: {out}"

/-! ### The laws -/

def laws (_ : Unit) : IO Outcome := do
  let n := 4096
  let x ← hide (bases64 n)
  let y ← hide (bases32 n)
  let two ← hide 2
  let three ← hide 3
  let none0 ← hide 0
  let twoI : Int ← hide 2
  let threeI : Int ← hide 3
  let mut out : List String := []
  for i in List.finRange n do
    let a := x[i]
    let b := y[i]
    let c : Complex64 := ⟨a, x.data.getD ((i.val * 31 + 7) % n) 0⟩
    let d : Complex32 := ⟨b, y.data.getD ((i.val * 31 + 7) % n) 0⟩
    let eq64 (u v : Float) := u.toBits == v.toBits
    let eq32 (u v : Float32) := u.toBits == v.toBits
    let eqC (u v : Complex64) := eq64 u.re v.re && eq64 u.im v.im
    let eqD (u v : Complex32) := eq32 u.re v.re && eq32 u.im v.im
    let checks : List (String × Bool) := [
      ("Float64 x^2", eq64 (a ^ 2) (a * a) && eq64 (a ^ two) (a * a) && eq64 (a ^ twoI) (a * a)),
      ("Float64 x^3", eq64 (a ^ 3) (a * a * a) && eq64 (a ^ three) (a * a * a) && eq64 (a ^ threeI) (a * a * a)),
      ("Float64 x^0", eq64 (a ^ 0) 1 && eq64 (a ^ none0) 1),
      ("Float32 x^2", eq32 (b ^ 2) (b * b) && eq32 (b ^ two) (b * b) && eq32 (b ^ twoI) (b * b)),
      ("Float32 x^3", eq32 (b ^ 3) (b * b * b) && eq32 (b ^ three) (b * b * b) && eq32 (b ^ threeI) (b * b * b)),
      ("Complex64 z^2", eqC (c ^ 2) (c * c) && eqC (c ^ two) (c * c) && eqC (c ^ twoI) (c * c)),
      ("Complex64 z^3", eqC (c ^ 3) (c * c * c) && eqC (c ^ three) (c * c * c) && eqC (c ^ threeI) (c * c * c)),
      ("Complex32 z^2", eqD (d ^ 2) (d * d) && eqD (d ^ two) (d * d) && eqD (d ^ twoI) (d * d)),
      ("Complex32 z^3", eqD (d ^ 3) (d * d * d) && eqD (d ^ three) (d * d * d) && eqD (d ^ threeI) (d * d * d)),
      ("Float64 ‖x‖₂²", eq64 ‖a‖₂² (a ^ 2)), ("Float32 ‖x‖₂²", eq32 ‖b‖₂² (b ^ 2)),
      ("Complex64 ‖z‖₂²", eq64 ‖c‖₂² (c.re ^ 2 + c.im ^ 2)), ("Complex32 ‖z‖₂²", eq32 ‖d‖₂² (d.re ^ 2 + d.im ^ 2)),
      ("pair ‖(x, z)‖₂²", eq64 ‖(a, c)‖₂² (a ^ 2 + (c.re ^ 2 + c.im ^ 2)))]
    for (what, ok) in checks do
      if !ok && out.length < 6 then out := out ++ [s!"{what} at {a} / {b} (entry {i.val})"]
  return if out.isEmpty then .holds s!"{n} bases of every kind, literal, Nat and Int exponents, bit for bit"
    else .refuted s!"{out}"

/-! ### The squared norm of a tensor -/

/-- The bits of the squared norms of this process: what must not depend on the number of threads. -/
def normBits (_ : Unit) : List Nat := Id.run do
  let mut out : List Nat := []
  for n in [1, 7, 1000, 100003, 2000003] do
    let x : Float^[n] := Tensor.ofFn fun i => (Float.ofNat ((i.val * 7919) % 100003) - 50001.0) / 20011.0
    let y : Float32^[n] := Tensor.ofFn fun i => (Float32.ofNat ((i.val * 7919) % 100003) - 50001.0) / 20011.0
    out := out ++ [‖x‖₂².toBits.toNat, (inner Float x x).toBits.toNat, ‖y‖₂².toBits.toNat, (inner Float32 y y).toBits.toNat]
  return out

def normInner (_ : Unit) : IO Outcome := do
  let b := normBits ()
  let pairs := (List.range (b.length / 2)).filter fun i => b.getD (2 * i) 0 != b.getD (2 * i + 1) 0
  return if pairs.isEmpty then .holds s!"{b}" else .refuted s!"‖x‖₂² is not ⟪x, x⟫: {pairs}"

/-- `‖x‖₂² = ⟪x, x⟫` in each of four processes, and the same bits in all. -/
def norms (_ : Unit) : IO Outcome := do
  let mut out : List (String × String) := []
  for s in ["default", "serial", "team", "jit-off"] do
    match ← Tuning.under "powers/inner/rnorm-sq" s with
    | .holds d => out := out ++ [(s, d)]
    | o => return o
  let first := (out.headD ("", "")).2
  return match out.find? (·.2 != first) with
  | none => .holds "lengths 1 to 2000003 at Float64 and Float32: ‖x‖₂² is ⟪x, x⟫, the same bits with 1 thread, 7 threads, the default and no JIT"
  | some (s, d) => .refuted s!"default: {first}; {s}: {d}"

def mk (loc name : String) (layer : Layer) (gap : Gap) (target : Target) (breaks : Option Lean.Name) (doc : String)
    (run : Unit → IO Outcome) : Test :=
  { name := "powers/" ++ name, target, breaks, layer, gap, doc, run, loc }

def hidden : List Test := [
  mk here% "inner/maps" .exactCore Gaps.mapCode (trusted% KernelLang.Host.MapCode.compileAt "compiles the tree at the call site") none
    "Maps with powers in this process." mapsInner,
  mk here% "inner/rnorm-sq" .exactCore Gaps.mapCode (target% KernelLang.Host.Compiled.trustedCall) none
    "Squared norms in this process." normInner]

def tests : List Test := [
  mk here% "kernel" .exactCore Gaps.printedC (target% KernelLang.Host.Compiled.trustedCall)
    (some ``KernelLang.Host.Compiled.Lemmas.runAt_eq)
    "x[gid] ^ n in a compiled kernel and in the JIT for n from 0 to 9, 2^24 + 1, 2^31, 2^53 + 1, 2^64, 2^70, 2^1024, on \
    1024 bases of every kind (signed zeros, infinities, NaN, negative, subnormal, near 1), against the semantics \
    (products for n ≤ 3, the C library's pow above)." kernelPowers,
  mk here% "literals" .exactCore Gaps.literalCalls (target% KernelLang.Host.Compiled.trustedCall)
    (some ``KernelLang.Host.Compiled.Lemmas.runAt_eq)
    "Powers, exp, log, sin, cos and sqrt of literals inside a kernel, precompiled and by the JIT: a C compiler that \
    folds the call when it builds the kernel computes powf in double precision and rounds twice." literalPowers,
  mk here% "maps" .exactCore Gaps.mapCode (trusted% KernelLang.Host.MapCode.compileAt "compiles the tree at the call site")
    (some ``Host.Lemmas.toVector_mapRunFn₁)
    "x ^ n in the lambda of Tensor.map at Float64 and Float32 and of the real parts of Tensor.cmap at Complex64 \
    (MapExpr.npow, RealMapExpr.npow), against Tensor.ofFn of the same lambda, in processes with the default settings, \
    the JIT off, one thread and 7 threads." fun _ => under4 "powers/inner/maps",
  { mk here% "literal/kernel" .plumbing Gaps.literalCalls (target% KernelLang.Host.Compiled.trustedCall)
      (some ``KernelLang.Host.Compiled.Lemmas.runAt_eq)
      "The kernel cos(0.85) precompiled with NumLean's own flags and by the JIT, against the semantics: at Float32 clang \
      folds the call when it builds the kernel, in double precision." kernelLit
    with certified := some "Certified.LiteralKernel" },
  { mk here% "literal/scalar" .plumbing Gaps.literalCalls (trusted% FastLiterals.float32OfScientificFast "an inline extern: the literal is a constant for the C compiler")
      (some ``scalarLits_eq)
      "Float32.cos 0.85, sin 0.68, exp 6.2, log 0.9999999, tanh 0.05 in a compiled Lean definition against the same \
      functions at arguments known at run time: no kernel, only NumLean's literals." scalarLit
    with certified := some "Certified.LiteralScalar" },
  mk here% "literal/of-fn" .plumbing Gaps.literalCalls (target% KernelLang.Host.Compiled.trustedCall) none
    "Tensor.ofFnK fun i => x[i] * cos 0.85 at Float32 against cos at run time." ofFnLitTest,
  mk here% "laws" .exactCore Gaps.printedC (trusted% Float64.powNat "the compiled match on the exponent")
    (some ``LawfulRoundingROps.npow_two)
    "x ^ 2 = x * x, x ^ 3 = x * x * x, x ^ 0 = 1 at Float64, Float32, Complex64, Complex32, the exponent a literal, a Nat \
    and an Int known at run time, and ‖x‖₂² at the scalars and a pair against its definition, bit for bit." laws,
  mk here% "rnorm-sq" .exactCore Gaps.printedC (target% KernelLang.Host.Compiled.trustedCall)
    (some ``Tensor.Lemmas.rnormSq_def)
    "‖x‖₂² of tensors of 1 to 2000003 entries against ⟪x, x⟫, and the same bits in processes with the default settings, \
    one thread, 7 threads and the JIT off (the parallel sum must not depend on the team)." norms]

end NumLeanNativeFalse.Powers
