import NumLeanNativeFalse.Device.Util

/-!
# The gaps of the OpenCL backend

What NumLeanOpenCL (`v4.37.0-rc2`, 9a5d610) believes without a proof. Its trusted base is stated once, in
`NumLeanOpenCL/Kernel/Run.lean`: that one launch of the text of `Kernel.toOpenCL k`, bound as `DevPlan.launch`
binds it, with the integers that `Kernel.deviceWidth` chose, stores what `Kernel.evalAll` computes at `CL K`. Since
`4996648` a buffer of integers on the device is its storage with a handle typed by its contents, a runtime that
cannot start stops the program; the elementary functions of the device scalars were the device's own (`devFn`) up
to `5bcacd4` and are logically the host's again (`deviceFn`).
Since `5bcacd4` every method of the device algebras, maps and copies is a kernel of NumLean's language, an argument
of an elementary function that reads no memory passes through a `volatile` (`k_opq`), and the driver rounds the global
size of a guarded launch up to a multiple of 64.
-/

namespace NumLeanNativeFalse.Gaps

open NumLean NumLean.KernelLang

/-- The gap `int-buffer-storage` on the device: the handles of device buffers of integers. -/
def deviceIntBuffer : Gap :=
  { intBufferStorage with
    id := "device-int-buffer"
    claim := "The integers a device kernel reads from a buffer are the ones the semantics reads, and are inside it"
    decls := [trusted% KernelLang.DevInts "an opaque handle of a device buffer, indexed by its contents",
      target% CLBuffer.devInts32, target% CLBuffer.devInts64, target% CLBuffer.devIntsU32,
      target% CLBuffer.devIntsU64] }

/-- The OpenCL text of a kernel is the output of a printer, launched by a driver. -/
def deviceText : Gap where
  id := "device-text"
  claim := "The OpenCL that NumLean prints for a kernel, launched by NumLeanOpenCL, computes what the kernel means in Lean"
  kind := "printed code"
  doc := "Kernel.toOpenCL prints the text; packText rewrites its header (integers packed in vectors of 16, a real \
    by value as a value and a pointer); DevPlan.launch and the C runtime (or CLBuffer.kfast, a second binding in C) \
    bind the arguments and the grid; the device compiles and runs it. Nothing relates the text to the semantics."
  decls := [target% KernelLang.launchCL, target% KernelLang.launchNewCL,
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
    memory, no runtime. The logical model has no failure. Before NumLeanOpenCL 4996648 a runtime that could not \
    start reported every failure with lean_panic_fn (a message and a default value) and the program went on; now a \
    pure entry point that fails stops the program (lean_internal_panic, exit code 1)."
  decls := [trusted% CLBuffer.launchArgs "the runtime launch; its failure has no logical counterpart",
    target% KernelLang.launchCL]
  status := "closed by NumLeanOpenCL 4996648 (a failure stops the program)"

/-- A fresh output is not filled when an unproved analysis says every scalar is stored. -/
def freshOutput : Gap where
  id := "fresh-output"
  claim := "An output that is not filled with zeros before a launch is stored entirely by it"
  kind := "analysis"
  doc := "Kernel.runNew allocates a fresh output and fills it with zeros only when DevPlan.fresh cannot tell that \
    the launch stores every scalar: Kernel.coversOut finds a store of the work item 0 at the position of the \
    group (Cover.prog). That analysis is not proved; where it is wrong the launch returns uninitialised memory."
  decls := [target% KernelLang.launchNewCL,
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

/-- The logical model of a device scalar is the host scalar, for the operations IEEE 754 fixes. -/
def deviceScalar : Gap where
  id := "device-scalar"
  claim := "A correctly rounded floating-point operation on the device gives exactly the bits of the same operation on the host"
  kind := "model of the device"
  doc := "CLFloat32 is logically the host Float32, and + - * / sqrt, comparisons, min, max, abs, floor, fma on it are \
    the host's (CLFloat32.toHost_add, toHost_div, toHost_sqrt, …); at run time an operation on scalars on the device \
    is a device kernel, and inside a printed kernel the device's own instruction. OpenCL promises the host's \
    bits for + - *, fma and comparisons; for a Float32 division it allows 2.5 units in the last place, for a square root 3, unless the \
    device says that it rounds them correctly (then the build asks for it: -cl-fp32-correctly-rounded-divide-sqrt). On a device that \
    does not, toHost_div and toHost_sqrt are false at run time. Before NumLeanOpenCL \
    4996648 the elementary functions (exp, log, sin, …) were the host's too, and the device's last bit refuted it \
    (gap device-fn now)."
  decls := [trusted% CLFloat32 "logically the host scalar", target% CLFloat32.add, target% CLFloat32.div,
    target% CLFloat32.sqrt]
  status := "refuted for / and sqrt on a device that does not round them correctly (Intel Iris Xe); open for the other operations"

/-- The device's elementary functions against the host's, which are their logical bodies. -/
def deviceFn : Gap where
  id := "device-fn"
  claim := "exp, log, sin, … of the device scalars, alone and inside a device kernel, give the bits of the host's functions"
  kind := "model of the device"
  doc := "The logical body of an elementary function of a device scalar is the host's function of its value \
    (CLFloat32.toHost_exp : (exp a).toHost = Float32.exp a.toHost). A scalar runs it on the host, so it holds there, \
    unless NUMLEAN_OPENCL_SCALAR_FN=device. A device kernel that calls exp, log, sin, cos, tanh or pow runs the \
    device's built-in, whose last bit no standard fixes, and its semantics at CL K is the host's function: \
    NumLeanOpenCL documents that the trusted base is unsound there (scalarFnOnDevice, \
    docs/design/device-scalars.md, decision of 2026-11-23). From 4996648 to 5bcacd4 the functions were an opaque \
    devFn f, the device's own, and these kernels agreed with it. With NUMLEAN_OPENCL_SCALAR_FN=device both sides are \
    the device's: there they must be one function, also for literals (k_opq)."
  decls := [target% CLFloat32.exp, target% CLFloat64.exp, trusted% scalarFnOnDevice "reads NUMLEAN_OPENCL_SCALAR_FN, in C",
    target% KernelLang.launchCL]
  status := "refuted, documented (NumLeanOpenCL docs/design/device-scalars.md: accepted on 2026-11-23)"

/-- What a test in a process with `NUMLEAN_OPENCL_SCALAR_FN=device` assumes. -/
def deviceMode : String := "NUMLEAN_OPENCL_SCALAR_FN=device, an opt-in documented as unsound"

end NumLeanNativeFalse.Gaps
