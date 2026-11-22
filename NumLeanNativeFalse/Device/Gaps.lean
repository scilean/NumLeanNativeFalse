import NumLeanNativeFalse.Device.Util

/-!
# The gaps of the OpenCL backend

What NumLeanOpenCL (`kernel-port`) believes without a proof. Its trusted base is stated once, in
`NumLeanOpenCL/Kernel/Run.lean`: that one launch of the text of `Kernel.toOpenCL k`, bound as `DevPlan.launch`
binds it, with the integers that `Kernel.deviceWidth` chose, stores what `Kernel.evalTensor` computes at `CL K`.
-/

namespace NumLeanNativeFalse.Gaps

open NumLean NumLean.KernelLang

/-- The OpenCL text of a kernel is the output of a printer, launched by a driver. -/
def deviceText : Gap where
  id := "device-text"
  claim := "The OpenCL that NumLean prints for a kernel, launched by NumLeanOpenCL, computes what the kernel means in Lean"
  kind := "printed code"
  doc := "Kernel.toOpenCL prints the text; packText rewrites its header (integers packed in vectors of 16, a real \
    by value as a value and a pointer); DevPlan.launch and the C runtime (or CLBuffer.kfast, a second binding in C) \
    bind the arguments and the grid; the device compiles and runs it. Nothing relates the text to the semantics."
  decls := [target% KernelLang.runCL, target% KernelLang.runNewCL,
    trusted% KernelLang.Kernel.toOpenCL "its output is compiled and run by the device",
    trusted% KernelLang.packText "rewrites the header of the printed text",
    trusted% KernelLang.DevPlan.launch "binds the arguments and the grid",
    trusted% CLBuffer.kfast "a second binding of a launch, in C"]

/-- A launch can fail, and the logical model has no failure. -/
def refusedLaunch : Gap where
  id := "refused-launch"
  claim := "When the device refuses to run a kernel, the program stops instead of returning a made-up result"
  kind := "error handling"
  doc := "A launch can fail: too many arguments, a work-group larger than the device has, a build error, no \
    memory. The logical model has no failure; the runtime reports it on standard error and the program goes on \
    with the output buffers as they were."
  decls := [trusted% CLBuffer.launchArgs "the runtime launch; its failure has no logical counterpart",
    target% KernelLang.runCL]

/-- A fresh output is not filled when an unproved analysis says every scalar is stored. -/
def freshOutput : Gap where
  id := "fresh-output"
  claim := "An output that is not filled with zeros before a launch is stored entirely by it"
  kind := "analysis"
  doc := "Kernel.runNew allocates a fresh output and fills it with zeros only when DevPlan.fresh cannot tell that \
    the launch stores every scalar: Kernel.coversOut finds a store of the work item 0 at the position of the \
    group (Cover.prog). That analysis is not proved; where it is wrong the launch returns uninitialised memory."
  decls := [target% KernelLang.runNewCL,
    trusted% KernelLang.Kernel.coversOut "an analysis without a proof decides that no fill is needed",
    trusted% KernelLang.DevPlan.fresh "decides that no fill is needed"]

/-- The decisions of a launch are kept in a memo. -/
def launchMemo : Gap where
  id := "launch-memo"
  claim := "The decisions and the text kept for a kernel are those of the kernel being launched"
  kind := "believed data"
  doc := "decisionOf keeps the integer width and the flag all_in per kernel object and launchNums (the grid, the \
    sizes, the extents, the int parameters, the ranges of the integer buffers: everything they read); memoFor \
    keeps the plan and the text per kernel object, found by its address or by its structure."
  decls := [trusted% KernelLang.decisionOf "a memo of the decisions of a launch",
    trusted% memoFor "a memo of the plan and the text, by object"]

/-- The logical model of a device scalar is the host scalar. -/
def deviceScalar : Gap where
  id := "device-scalar"
  claim := "A floating-point operation on the device gives exactly the bits of the same operation on the host"
  kind := "model of the device"
  doc := "CLFloat32 is logically the host Float32, and every operation on it is the host's (CLFloat32.toHost_add, \
    toHost_exp, …); at run time an operation on scalars on the device is a device kernel, and inside a printed \
    kernel the device's own instruction. IEEE 754 and OpenCL promise the host's bits for + - * and comparisons, a \
    device may promise them for / and sqrt, and nobody promises them for exp, log, sin, cos."
  decls := [trusted% CLFloat32 "logically the host scalar", target% CLFloat32.add, target% CLFloat32.div,
    target% CLFloat32.sqrt, target% CLFloat32.exp, target% CLFloat32.log, target% CLFloat32.sin, target% CLFloat32.cos]

end NumLeanNativeFalse.Gaps
