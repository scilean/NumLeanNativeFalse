import NumLeanNativeFalse.Host.WorkGroups

/-!
# `False`, from a step that reads the shared array it stores to

`s[lid] := s[(lid + 1) % 4]` rotates a shared array in the semantics, where a step reads the shared arrays as they were when it began. The
code of the host stores at once, so the last work item reads what the first one stored. `Kernel.codegenIssues` names such a kernel as one
that no code can be printed for; the JIT does not ask, and no hypothesis of `Kernel.run` excludes it (`rotate_independent`).
-/

namespace Certified

open NumLean NumLean.Tensor NumLean.KernelLang NumLeanNativeFalse NumLeanNativeFalse.WorkGroups

def fourIns : Ins Float [.real] := (AnyBuf.ofTensor (Tensor.ofFn fun i => i.val.toFloat : Float^[4]), ())

def fourBits (t : Float^[4]) : List UInt64 := (List.finRange 4).map fun i => t[i].toBits

def zeros4 : Float^[4] := Tensor.ofFn fun _ => 0

theorem sharedStep_ne : fourBits (rotate.run () fourIns [1] zeros4 (rotate_independent _ _ _)) ≠
    fourBits (rotate.evalTensor () fourIns [1] zeros4) := by native_decide

theorem false_of_sharedStep : False := sharedStep_ne (congrArg fourBits (Kernel.Lemmas.run_eq _ _ _ _ _ _))

#print axioms false_of_sharedStep

end Certified
