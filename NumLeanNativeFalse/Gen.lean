import NumLeanNativeFalse.Util

/-!
# Random kernels

Random trees of the IR over one signature. The trees are **float-free**: a real is loaded, selected, negated,
compared, or it is `real(i % 4096)`; there is no real arithmetic that rounds. So the reals carry what the
integers, the branches, the loops and the loads did, and a difference between host and device is not one of
floating point.

A generator is a function of a seed (`ch s i n` is the choice number `i` below `n`, `sub s i` the seed of the part
number `i`), so a kernel is named by one number on every machine.
-/

namespace NumLeanNativeFalse.Gen

open KernelLang NumLean

/-- Two `int` parameters and a `bool`; a buffer of reals, a buffer of 32-bit integers, a buffer of reals. -/
abbrev FS : Sig := { params := [.int, .int, .bool], bufs := [.real, .int, .real] }

def sub (s : UInt64) (i : UInt64) : UInt64 :=
  let z := (s + i * 0x9E3779B97F4A7C15 + 0x632BE59BD9B4E019)
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

def ch (s : UInt64) (i : UInt64) (n : Nat) : Nat := (sub s (i + 1000)).toNat % max n 1

def oneOf {α : Type u} (s : UInt64) (i : UInt64) (d : α) (xs : List α) : α := xs.getD (ch s i xs.length) d

def intVars : (Γ : List Ty) → List (Var Γ .int)
  | [] => []
  | .int :: Γ => .here :: (intVars Γ).map .there
  | _ :: Γ => (intVars Γ).map .there

def realVars : (Γ : List Ty) → List (Var Γ .real)
  | [] => []
  | .real :: Γ => .here :: (realVars Γ).map .there
  | _ :: Γ => (realVars Γ).map .there

def boolVars : (Γ : List Ty) → List (Var Γ .bool)
  | [] => []
  | .bool :: Γ => .here :: (boolVars Γ).map .there
  | _ :: Γ => (boolVars Γ).map .there

instance {Γ : List Ty} : Inhabited (Expr FS Γ .int) := ⟨.gid⟩
instance {Γ : List Ty} : Inhabited (Expr FS Γ .bool) := ⟨.litBool true⟩
instance {Γ : List Ty} : Inhabited (Expr FS Γ .real) := ⟨.litNat 0⟩
instance {Γ : List Ty} : Inhabited (Stmt FS Γ) := ⟨.skip⟩

def smallLits : List Int := [0, 1, -1, 2, 3, 5, 7, -3, 10, 16, 31, 64, 100, 255]
def edgeLits : List Int := [46340, 46341, 65535, 65536, 2147483647, -2147483648, 2147483648, 3037000499,
  3037000500, 4294967296, 1099511627776, 9223372036854775807, -9223372036854775808, -2147483649]

def gLit (s : UInt64) : Int :=
  if ch s 0 5 == 0 then oneOf s 1 0 edgeLits else oneOf s 1 0 smallLits

def iops : List IBin := [.add, .add, .sub, .sub, .mul, .mul, .div, .mod, .min, .max]
def cmps : List Cmp := [.lt, .le, .eq, .ne]
def rmm : List RBin := [.min, .max]
def rna : List RUn := [.neg, .abs]

/-- A clamp of an integer expression: a remainder, or a `min` of a `max`. The `wide` ones reach 62 bits. -/
def clamp {Γ : List Ty} (s : UInt64) (e : Expr FS Γ .int) (wide : Bool := false) : Expr FS Γ .int :=
  match ch s 0 (if wide then 5 else 3) with
  | 0 => .ibin .mod e (.litInt (oneOf s 1 7 [3, 7, 16, 100, 1000, 65536]))
  | 1 => .ibin .min (.ibin .max e (.litInt (oneOf s 1 0 [0, -5, -100, -70000]))) (.litInt (oneOf s 2 9 [9, 50, 1000, 70000]))
  | 2 => .ibin .mod e (.ibin .add (.len (.here : Var FS.bufs .real)) (.litInt (oneOf s 1 0 [0, 1, -1])))
  | 3 => .ibin .mod e (.litInt (oneOf s 1 7 [2147483647, 4294967296, 1099511627776, 3037000500]))
  | _ => .ibin .min (.ibin .max e (.litInt (oneOf s 1 0 [-2147483648, -4611686018427387904, -3000000000])))
      (.litInt (oneOf s 2 9 [2147483647, 4611686018427387904, 3000000000]))

mutual

partial def gInt (Γ : List Ty) (d : Nat) (s : UInt64) : Expr FS Γ .int :=
  if d == 0 || ch s 0 4 == 0 then
    let vs := (intVars Γ).map Expr.var
    match ch s 1 8 with
    | 0 => .param .here
    | 1 => .param (.there .here)
    | 2 => .gid
    | 3 => if ch s 2 2 == 0 then .len (.here : Var FS.bufs .real) else .len (.there .here : Var FS.bufs .int)
    | 4 => .litInt (gLit (sub s 2))
    | _ => oneOf s 3 (.litInt (gLit (sub s 2))) vs
  else
    match ch s 1 12 with
    | 0 => .ineg (gInt Γ (d - 1) (sub s 1))
    | 1 => .load (.there .here) (gInt Γ (d - 1) (sub s 1))
    | 2 => .select (gBool Γ (d - 1) (sub s 1)) (gInt Γ (d - 1) (sub s 2)) (gInt Γ (d - 1) (sub s 3))
    | 3 | 4 => clamp (sub s 4) (gInt Γ (d - 1) (sub s 1))
    | _ => .ibin (oneOf s 2 .add iops) (gInt Γ (d - 1) (sub s 1)) (gInt Γ (d - 1) (sub s 2))

partial def gBool (Γ : List Ty) (d : Nat) (s : UInt64) : Expr FS Γ .bool :=
  if d == 0 || ch s 0 5 == 0 then
    let vs := (boolVars Γ).map Expr.var
    match ch s 1 4 with
    | 0 => .litBool (ch s 2 2 == 0)
    | 1 => .param (.there (.there .here))
    | _ => oneOf s 3 (.icmp .lt .gid (.litInt (gLit (sub s 2)))) vs
  else
    match ch s 1 8 with
    | 0 => .not (gBool Γ (d - 1) (sub s 1))
    | 1 => .and (gBool Γ (d - 1) (sub s 1)) (gBool Γ (d - 1) (sub s 2))
    | 2 => .or (gBool Γ (d - 1) (sub s 1)) (gBool Γ (d - 1) (sub s 2))
    | 3 => .rcmp (oneOf s 2 .lt cmps) (gReal Γ (d - 1) (sub s 1)) (gReal Γ (d - 1) (sub s 2))
    | _ => .icmp (oneOf s 2 .lt cmps) (gInt Γ (d - 1) (sub s 1)) (gInt Γ (d - 1) (sub s 2))

partial def gReal (Γ : List Ty) (d : Nat) (s : UInt64) : Expr FS Γ .real :=
  if d == 0 || ch s 0 5 == 0 then
    let vs := (realVars Γ).map Expr.var
    match ch s 1 4 with
    | 0 => .litNat (ch s 2 100)
    | 1 => .load .here .gid
    | _ => oneOf s 3 (.load (.there (.there .here)) .gid) vs
  else
    match ch s 1 9 with
    | 0 | 1 => .load .here (gInt Γ (d - 1) (sub s 1))
    | 2 => .load (.there (.there .here)) (gInt Γ (d - 1) (sub s 1))
    | 3 | 4 => .toReal (.ibin .mod (gInt Γ (d - 1) (sub s 1)) (.litInt 4096))
    | 6 => .rbin (oneOf s 2 .min rmm) (gReal Γ (d - 1) (sub s 1)) (gReal Γ (d - 1) (sub s 2))
    | 7 => .runa (oneOf s 2 .neg rna) (gReal Γ (d - 1) (sub s 1))
    | _ => .select (gBool Γ (d - 1) (sub s 1)) (gReal Γ (d - 1) (sub s 2)) (gReal Γ (d - 1) (sub s 3))

end

/-- An integer value to assign: always clamped (the integers of the semantics have no bound: a chain of assignments
that square would not end in this life). Outside loops some clamps are as wide as 62 bits; inside loops they are
narrow, because the range analysis of a launch walks a loop until its ranges are stable. -/
def gAssignInt (Γ : List Ty) (d : Nat) (inLoop : Bool) (s : UInt64) : Expr FS Γ .int :=
  clamp (sub s 2) (gInt Γ d (sub s 1)) (wide := !inLoop)

def gAssign (Γ : List Ty) (d : Nat) (inLoop : Bool) (s : UInt64) : Stmt FS Γ :=
  let is := intVars Γ
  let rs := realVars Γ
  let bs := boolVars Γ
  match ch s 0 5 with
  | 0 | 1 | 2 =>
    match is[ch s 1 is.length]? with
    | some v => .assign v (gAssignInt Γ d inLoop (sub s 1))
    | none => .skip
  | 3 =>
    match rs[ch s 1 rs.length]? with
    | some v => .assign v (gReal Γ d (sub s 1))
    | none => .skip
  | _ =>
    match bs[ch s 1 bs.length]? with
    | some v => .assign v (gBool Γ d (sub s 1))
    | none => .skip

mutual

partial def gStmt (Γ : List Ty) (d loops : Nat) (s : UInt64) : Stmt FS Γ :=
  if d == 0 then gAssign Γ 2 (loops > 0) (sub s 1)
  else
    match ch s 0 10 with
    | 0 | 1 | 2 => gAssign Γ 3 (loops > 0) (sub s 1)
    | 3 => .seq (gStmt Γ (d - 1) loops (sub s 1)) (gStmt Γ (d - 1) loops (sub s 2))
    | 4 => .ite (gBool Γ 2 (sub s 1)) (gStmt Γ (d - 1) loops (sub s 2)) (gStmt Γ (d - 1) loops (sub s 3))
    | 5 => .letMut (gAssignInt Γ 2 (loops > 0) (sub s 1)) (gSeq (.int :: Γ) (d - 1) loops (sub s 2))
    | 6 => .letMut (gReal Γ 2 (sub s 1)) (gSeq (.real :: Γ) (d - 1) loops (sub s 2))
    | 7 | 8 =>
      if loops ≥ 2 then gAssign Γ 3 true (sub s 1)
      else
        let lo : Expr FS Γ .int := match ch s 1 3 with
          | 0 => .litInt (oneOf s 2 0 [0, 1, -2, 3])
          | 1 => clamp (sub s 3) (gInt Γ 1 (sub s 4))
          | _ => .ibin .max (gInt Γ 1 (sub s 4)) (.litInt (oneOf s 2 0 [0, -3]))
        let hi : Expr FS Γ .int := match ch s 5 4 with
          | 0 => .ibin .add lo (.litInt (oneOf s 6 4 [0, 1, 4, 6, -1]))
          | 1 => .ibin .min (gInt Γ 2 (sub s 7)) (.ibin .add lo (.litInt (oneOf s 6 5 [1, 3, 5])))
          | 2 => .ibin .add lo (.ibin .mod (gInt Γ 1 (sub s 7)) (.litInt 5))
          | _ => .ibin .min (.param .here) (.ibin .add lo (.litInt 6))
        .forRange lo hi (gSeq (.int :: Γ) (d - 1) (loops + 1) (sub s 8))
    | _ => .letMut (gBool Γ 2 (sub s 1)) (gSeq (.bool :: Γ) (d - 1) loops (sub s 2))

partial def gSeq (Γ : List Ty) (d loops : Nat) (s : UInt64) : Stmt FS Γ :=
  let k := ch s 0 3
  (List.range k).foldl (fun acc i => .seq acc (gStmt Γ d loops (sub s (i.toUInt64 + 2)))) (gStmt Γ d loops (sub s 1))

end

/-- A kernel: an `int`, a `real`, an `int` and a `bool` local, statements, the returned real. -/
def gKernel (s : UInt64) : Kernel .real :=
  let e0 := gAssignInt [] 2 false (sub s 1)
  let e1 := gReal [.int] 2 (sub s 2)
  let e2 := gAssignInt [.real, .int] 2 false (sub s 3)
  let e3 := gBool [.int, .real, .int] 2 (sub s 4)
  let Γ : List Ty := [.bool, .int, .real, .int]
  { sig := FS, body := .letMut e0 (.letMut e1 (.letMut e2 (.letMut e3 (.seq (gSeq Γ 3 0 (sub s 5)) (.ret (gReal Γ 3 (sub s 6))))))) }

def tbuf (m : Nat) (seed : Nat) : Tensor Int32 (Fin m) := Tensor.ofFn fun i =>
  let v := (i.val * 7919 + seed * 104729) % 23
  if v == 0 then Int32.ofInt (-2147483648)
  else if v == 1 then Int32.ofInt 2147483647
  else if v < 6 then Int32.ofInt (-(v : Int))
  else Int32.ofNat ((i.val * 31 + seed) % (m + 3))

def paramSets : List (Int × Int) :=
  [(3, 5), (0, -1), (17, 40), (-7, 2), (2147483647, 3), (5, -2147483648), (46341, 46341), (4294967296, 7),
   (9223372036854775807, 2), (-9223372036854775808, -1), (100000, 100000), (3037000500, 3037000500)]


end NumLeanNativeFalse.Gen
