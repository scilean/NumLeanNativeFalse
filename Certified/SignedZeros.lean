import NumLeanNativeFalse.Host.Jit

/-!
# `False`, from `-fno-signed-zeros` of GCC, which the text of a kernel says it detects

`Dialect.hostGuards`: under a flag that changes what its operations compute, `-fno-signed-zeros` by name, a kernel does not compile,
stops the program at its first launch, or agrees bit for bit. GCC with this flag drops the addition of `x + 0.0`, so that `-0.0` stays
`-0.0`, and folds the `signbit(z + 0.0)` of the probe too, so the probe finds nothing.

The process that elaborates this module is told of a compiler (`Host.Jit.ccSet`, a safe `BaseIO` action; `NUMLEAN_CC` in the environment does
the same): a script that calls GCC with the flag, written here into a new directory of the system's temporary files, and removed by the last
command. The library of the kernel stays in the cache of the JIT, under a key with the path of the script, so no other process finds it.
**This module builds only where `gcc` is GCC** (written with 13.3).
-/

namespace Certified

open NumLean NumLean.KernelLang NumLean.Tensor

run_cmd do
  let gcc ← try pure ((← IO.Process.output { cmd := "gcc", args := #["--version"] }).exitCode == 0) catch _ => pure false
  unless gcc do throwError "Certified.SignedZeros needs gcc"
  let script := (← IO.FS.createTempDir) / "gcc.sh"
  IO.FS.writeFile script "#!/bin/sh\nexec gcc \"$@\" -fno-signed-zeros\n"
  IO.setAccessRights script { user := { read := true, write := true, execution := true } }
  -- the command, and what the key of the disk says of it
  Host.Jit.ccSet s!"{script}\n{script} -fno-signed-zeros"

def addZero : ElemKernel .real := kernel% [x] => return x[gid] + 0.0

/-- Eight times `-0.0`. -/
def minusZeros : Ins Float32 [.real] := (AnyBuf.ofTensor (Tensor.ofFn fun _ => -0.0 : Tensor Float32 (Fin 8)), ())

def zeroBits (t : Tensor Float32 (Fin 8)) : List UInt32 := (List.finRange 8).map fun i => t[i].toBits

/-- `0x80000000` eight times by the launch, `0` by the semantics. -/
theorem signedZeros_ne : zeroBits (addZero.runFlat () minusZeros [8]) ≠
    zeroBits (addZero.toKernel.evalTensor () minusZeros [8] (Tensor.ofFn fun _ => 0)) := by native_decide

theorem false_of_signedZeros : False := signedZeros_ne (congrArg zeroBits (Kernel.Lemmas.run_eq _ _ _ _ _ _))

#print axioms false_of_signedZeros

run_cmd do
  let script : System.FilePath := ((← Host.Jit.ccGet).splitOn "\n").headD ""
  if script.fileName == some "gcc.sh" then
    if let some dir := script.parent then
      IO.FS.removeFile script
      IO.FS.removeDir dir

end Certified
