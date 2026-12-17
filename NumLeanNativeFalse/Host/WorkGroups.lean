import NumLeanNativeFalse.Util
import NumLeanNativeFalse.Gaps

/-!
# Work-group programs with shared arrays

A step of a work-group program reads the shared arrays as they were when it began; its stores take effect, for all work items together, when
it ends (`IR/Prog.lean`). The code of the host runs a step as a loop over the work items that stores at once, which is the same only when
no step reads a shared array that it stores to (`Prog.stepsOK`). `Kernel.codegenIssues` lists a kernel with such a step among those that the
code generator cannot print; no theorem asks for it (`Kernel.Independent` asks that the *stores* go to different places).

* `work-groups/agree`: programs within the rule, against the semantics;
* `work-groups/step-reads-its-stores`: programs outside it, which must not run compiled code.
-/

namespace NumLeanNativeFalse.WorkGroups

open NumLean NumLean.Tensor NumLean.KernelLang

/-- Every work item adds what its neighbours stored in the step before. -/
def neighbours : Kernel := kernel% [x] -> [out] shared [s[4]] items 4 =>
  let mut acc : real := 0
  s[lid] := x[gid * 4 + lid]
  syncgroup
  for t in [0:3] do
    acc := acc * 0.5 + s[(lid + t) % 4]
    syncgroup
  out[gid * 4 + lid] := acc

/-- Pairs in a shared array, exchanged into another one. -/
def pairs : Kernel := kernel% [x] -> [out] shared [s[4] : real[2], t[4] : real[2]] items 4 =>
  s[lid] := vec(x[gid * 4 + lid], x[gid * 4 + lid + 1])
  syncgroup
  t[lid] := vec(s[(lid + 1) % 4][1], s[lid][0])
  syncgroup
  out[gid * 4 + lid] := t[lid][0] * 10.0 + t[(lid + 3) % 4][1]

/-- **Every work item stores the entry of its neighbour**: the array rotated. -/
def rotate : Kernel := kernel% [x] -> [out] shared [s[4]] items 4 =>
  s[lid] := x[gid * 4 + lid]
  syncgroup
  s[lid] := s[(lid + 1) % 4]
  syncgroup
  out[gid * 4 + lid] := s[lid]

/-- The parts of a shared pair exchanged: every work item reads its own entry only. -/
def swapPair : Kernel := kernel% [x] -> [out] shared [s[4] : real[2]] items 4 =>
  s[lid] := vec(x[gid * 4 + lid], 7.0)
  syncgroup
  s[lid] := vec(s[lid][1], s[lid][0])
  syncgroup
  out[gid * 4 + lid] := s[lid][0] * 100.0 + s[lid][1]

/-! ### The proofs of independence that a launch asks for -/

section

open NumLean.KernelLang.Prog.Lemmas

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- A step with one store, to a shared array at the local index. -/
theorem stepSafe_lid {S : Sig} {shared : List Ty} {Γ : List Ty} (n : Nat) (gdims : List Nat) (params : Env R S.params)
    (bufs : Bufs R S.bufs) (g : Nat) {τ : Ty} (v : Var shared τ) (w : Var (shared ++ S.outs) τ) (hw : Var.split shared w = .inl v)
    (e : Expr (stepSig S shared 0) Γ τ) :
    Stmt.StepSafe (R := R) n gdims params bufs g (.store w (.param .here) e : Stmt (stepSig S shared 0) Γ) := by
  refine stepSafe_of_disjoint _ _ _ _ _ _ ?_ ?_
  · intro δ sh ρ lid
    simp [Write.sharedKeysAll, Stmt.writes, hw]
  · intro δ sh ρ ρ' lid lid' k hk hk'
    simp [Write.sharedKeysAll, Stmt.writes, hw, Expr.eval, stepCtx, Env.get] at hk hk'
    have h := hk.symm.trans hk'
    simp only [Prod.mk.injEq, true_and] at h
    exact Fin.ext (by exact_mod_cast h)

/-- The same after an assignment to a private variable. -/
theorem stepSafe_assign_lid {S : Sig} {shared : List Ty} {Γ : List Ty} (n : Nat) (gdims : List Nat) (params : Env R S.params)
    (bufs : Bufs R S.bufs) (g : Nat) {τ σ : Ty} (u : Var Γ σ) (a : Expr (stepSig S shared 0) Γ σ) (v : Var shared τ)
    (w : Var (shared ++ S.outs) τ) (hw : Var.split shared w = .inl v) (e : Expr (stepSig S shared 0) Γ τ) :
    Stmt.StepSafe (R := R) n gdims params bufs g
      (.seq (.assign u a) (.store w (.param .here) e) : Stmt (stepSig S shared 0) Γ) := by
  refine stepSafe_of_disjoint _ _ _ _ _ _ ?_ ?_
  · intro δ sh ρ lid
    simp [Write.sharedKeysAll, Stmt.writes, hw]
  · intro δ sh ρ ρ' lid lid' k hk hk'
    simp [Write.sharedKeysAll, Stmt.writes, hw, Expr.eval, stepCtx, Env.get] at hk hk'
    have h := hk.symm.trans hk'
    simp only [Prod.mk.injEq, true_and] at h
    exact Fin.ext (by exact_mod_cast h)

/-- **A launch is independent** when its steps are safe and the group `g` stores at `w g, …, w g + w - 1`. -/
theorem independent_of_keys (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (n w m : Nat)
    (hs : ∀ g, k.body.AllSteps (fun s => Stmt.StepSafe (R := R) k.groupSize [n] params bufs g s))
    (hk : ∀ g, ((k.evalGroup params bufs [n] g).flatMap (Write.scalarsAt 0)).map Prod.fst
      = (List.finRange w).map fun l => ((g * w + l.val : Nat) : Int)) :
    k.Independent params bufs [n] m := by
  refine Kernel.Lemmas.independent_of (fun g _ => raceFree_of_allSteps _ _ _ _ _ _ (hs g) () _) ?_
  unfold Kernel.outStores Kernel.stores
  rw [List.flatMap_assoc]
  refine Stores.Lemmas.independent_flatMap _ _ List.nodup_range (fun g _ => ?_) (fun i _ j _ a ha b hb _ hab => ?_)
  · unfold Stores.Independent
    refine List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) ?_
    rw [hk]
    refine (List.nodup_finRange w).map fun a b h => Fin.ext ?_
    simp only [Int.natCast_inj] at h
    omega
  · have ha' := hk i ▸ List.mem_map_of_mem (f := Prod.fst) ha
    have hb' := hk j ▸ List.mem_map_of_mem (f := Prod.fst) hb
    obtain ⟨la, _, ea⟩ := List.mem_map.mp ha'
    obtain ⟨lb, _, eb⟩ := List.mem_map.mp hb'
    have h1 := la.isLt
    have h2 := lb.isLt
    have e : i * w + la.val = j * w + lb.val := by exact_mod_cast ea.trans (hab.trans eb.symm)
    have q : (i * w + la.val) / w = (j * w + lb.val) / w := by rw [e]
    have p : 0 < w := by omega
    rwa [Nat.add_comm, Nat.add_mul_div_right _ _ p, Nat.div_eq_of_lt h1, Nat.add_comm (j * w), Nat.add_mul_div_right _ _ p,
      Nat.div_eq_of_lt h2, Nat.zero_add, Nat.zero_add] at q

theorem rotate_independent (x : BufView R .real) (n m : Nat) : rotate.Independent (R := R) () (x, ()) [n] m := by
  refine independent_of_keys rotate _ _ n 4 m (fun g => ?_) (fun g => ?_)
  · simp only [rotate, Prog.AllSteps]
    exact ⟨stepSafe_lid _ _ _ _ _ .here _ rfl _, stepSafe_lid _ _ _ _ _ .here _ rfl _,
      stepSafe_of_noShared _ _ _ _ _ _ (by decide), trivial⟩
  · unfold Kernel.evalGroup Kernel.initState Kernel.groupSize
    simp only [rotate, eval_seq, eval_skip]
    rw [out_eval_step, out_eval_of_noOut _ _ _ _ _ _ (by decide), out_eval_of_noOut _ _ _ _ _ _ (by decide)]
    simp [Stmt.writes, Write.toOuts, Var.split, Write.scalarsAt, Expr.eval, stepCtx, Var.idx, List.finRange_succ, axesSize,
      IBin.eval, Env.get]

theorem swapPair_independent (x : BufView R .real) (n m : Nat) : swapPair.Independent (R := R) () (x, ()) [n] m := by
  refine independent_of_keys swapPair _ _ n 4 m (fun g => ?_) (fun g => ?_)
  · simp only [swapPair, Prog.AllSteps]
    exact ⟨stepSafe_lid _ _ _ _ _ .here _ rfl _, stepSafe_lid _ _ _ _ _ .here _ rfl _,
      stepSafe_of_noShared _ _ _ _ _ _ (by decide), trivial⟩
  · unfold Kernel.evalGroup Kernel.initState Kernel.groupSize
    simp only [swapPair, eval_seq, eval_skip]
    rw [out_eval_step, out_eval_of_noOut _ _ _ _ _ _ (by decide), out_eval_of_noOut _ _ _ _ _ _ (by decide)]
    simp [Stmt.writes, Write.toOuts, Var.split, Write.scalarsAt, Expr.eval, stepCtx, Var.idx, List.finRange_succ, axesSize,
      IBin.eval, Env.get]

theorem pairs_independent (x : BufView R .real) (n m : Nat) : pairs.Independent (R := R) () (x, ()) [n] m := by
  refine independent_of_keys pairs _ _ n 4 m (fun g => ?_) (fun g => ?_)
  · simp only [pairs, Prog.AllSteps]
    exact ⟨stepSafe_lid _ _ _ _ _ .here _ rfl _, stepSafe_lid _ _ _ _ _ (.there .here) _ rfl _,
      stepSafe_of_noShared _ _ _ _ _ _ (by decide), trivial⟩
  · unfold Kernel.evalGroup Kernel.initState Kernel.groupSize
    simp only [pairs, eval_seq, eval_skip]
    rw [out_eval_step, out_eval_of_noOut _ _ _ _ _ _ (by decide), out_eval_of_noOut _ _ _ _ _ _ (by decide)]
    simp [Stmt.writes, Write.toOuts, Var.split, Write.scalarsAt, Expr.eval, stepCtx, Var.idx, List.finRange_succ, axesSize,
      IBin.eval, Env.get]

theorem neighbours_independent (x : BufView R .real) (n m : Nat) : neighbours.Independent (R := R) () (x, ()) [n] m := by
  refine independent_of_keys neighbours _ _ n 4 m (fun g => ?_) (fun g => ?_)
  · simp only [neighbours, Prog.AllSteps]
    exact ⟨stepSafe_assign_lid _ _ _ _ _ _ _ .here _ rfl _, ⟨stepSafe_of_noShared _ _ _ _ _ _ (by decide), trivial⟩,
      stepSafe_of_noShared _ _ _ _ _ _ (by decide), trivial⟩
  · unfold Kernel.evalGroup Kernel.initState Kernel.groupSize
    simp only [neighbours, eval_seq, out_eval_letMut, eval_skip]
    rw [out_eval_step, out_eval_of_noOut _ _ _ _ _ _ (by decide), out_eval_of_noOut _ _ _ _ _ _ (by decide)]
    simp [Stmt.writes, Write.toOuts, Var.split, Write.scalarsAt, Expr.eval, stepCtx, Var.idx, List.finRange_succ, axesSize,
      IBin.eval, Env.get]

end

/-! ### The tests -/

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R]
  [HasHostScalar R Rs]

/-- Two launches of the kernel object `K` on `n` groups, against the semantics. -/
def against (X : Prec R) (K : Kernel) (params : Env R K.sig.params) (ins : Ins R K.sig.bufs) (n m : Nat)
    (h : ∀ n m, K.Independent params (Ins.views K.sig.bufs ins) [n] m) : Outcome :=
  let init := vec m fun _ => X.ofFloat (-1)
  let spec := arr (K.evalTensorAt params ins [n] 0 init)
  match ranAs K params ins [n] init with
  | .error o => o
  | .ok said => compareBy X.bits X.fmt spec (arr (K.run params ins [n] init (h n m))) s!"{X.name}, {n} groups: {said}"

def each (X : Prec R) (bad : Bool) : List (String × Outcome) :=
  [1, 2, 500].flatMap fun n =>
    let ins : Ins R [.real] := (AnyBuf.ofTensor (marks X (4 * n)), ())
    if bad then
      [("s[lid] := s[(lid + 1) % 4]", against X rotate () ins n (4 * n) (rotate_independent _)),
       ("s[lid] := vec(s[lid][1], s[lid][0])", against X swapPair () ins n (4 * n) (swapPair_independent _))]
    else
      [("a sum over the neighbours", against X neighbours () ins n (4 * n) (neighbours_independent _)),
       ("pairs from one shared array to another", against X pairs () ins n (4 * n) (pairs_independent _))]

end

def tests : List Test := [
  { name := "work-groups/agree", loc := here%, target := target% Host.Jit.launchWith, breaks := some ``Kernel.Lemmas.run_eq,
    layer := .exactCore, gap := Gaps.printedC,
    doc := "Work-group programs of four work items whose steps read only shared arrays that they do not store to (a sum over the \
      neighbours in a loop of the group, pairs from one shared array to another), on 1, 2 and 500 groups, against the semantics.",
    run := fun _ => return cases (each p32 false ++ each p64 false) },
  { name := "work-groups/step-reads-its-stores", loc := here%, target := target% Host.Jit.launchWith,
    breaks := some ``Kernel.Lemmas.run_eq, layer := .plumbing, gap := Gaps.codegenIssues,
    certified := some "Certified.SharedStep",
    doc := "A step s[lid] := s[(lid + 1) % 4], and a step that exchanges the parts of its own shared pair: in the semantics a step reads the \
      shared arrays as they were when it began. Kernel.codegenIssues lists both kernels as ones that no code can be printed for, and \
      Kernel.run takes them with a proof of Kernel.Independent.",
    run := fun _ => return cases (each p64 true ++ each p32 true) }]

end NumLeanNativeFalse.WorkGroups
