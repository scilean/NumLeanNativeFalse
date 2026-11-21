import NumLeanNativeFalse.Basic

/-!
# The gaps

What NumLean, NumLeanOpenCL and NumLeanKernel believe without a proof, one `Gap` each. A test attacks one of them.
A new gap goes here, with every declaration it involves.
-/

namespace NumLeanNativeFalse.Gaps

/-- The per-element kernel that is launched is the text of a printer. -/
def printedKernel : Gap where
  id := "printed-kernel"
  claim := "The OpenCL code generated for a kernel computes what the kernel means in Lean"
  kind := "printed code"
  doc := "Kernel.toOpenCL is safe Lean that builds a string; a device compiles and runs it in place of \
    Kernel.evalTensor. Nothing relates the text to the semantics: the integer operations, the loops, the \
    sharing of subexpressions, the bounds tests, the literals and the choice of the integer width are all in it."
  decls := [trusted% KernelLang.Kernel.toOpenCL "its output is compiled and run by the device",
    target% KernelLang.runCL32, target% KernelLang.runCL64,
    trusted% KernelLang.Kernel.launchWidth "chooses the machine integers of the launch"]

/-- The same for store kernels, with an analysis that has no proof. -/
def printedStore : Gap where
  id := "printed-store-kernel"
  claim := "The OpenCL code generated for a scatter kernel writes what the kernel means in Lean"
  kind := "printed code"
  doc := "StoreKernel.toOpenCL is run in place of StoreKernel.evalTensor. The machine integers of a launch are \
    chosen by StoreKernel.intWidth when the polynomial test does not give 32 bits, and that interval analysis has \
    no soundness proof."
  decls := [trusted% KernelLang.StoreKernel.toOpenCL "its output is compiled and run by the device",
    trusted% KernelLang.StoreKernel.intWidth "an analysis without a soundness proof decides the integer width",
    target% KernelLang.runS32, target% KernelLang.runS64,
    target% KernelLang.runInPlaceS32, target% KernelLang.runInPlaceS64]

/-- The same for work-group programs: local memory and barriers. -/
def printedWorkGroup : Gap where
  id := "printed-work-group"
  claim := "The OpenCL code generated for a work-group program writes what the program means in Lean"
  kind := "printed code"
  doc := "WKernel.toOpenCL is run in place of WKernel.evalTensor: one kernel with __local arrays and barriers \
    that the printer places, and loads whose bounds tests it leaves out when the range analysis allows."
  decls := [trusted% KernelLang.WKernel.toOpenCL "its output is compiled and run by the device",
    target% KernelLang.runW32, target% KernelLang.runW64]

/-- A launch can fail, and the logical model has no failure. -/
def refusedLaunch : Gap where
  id := "refused-launch"
  claim := "When the GPU refuses to run a kernel, the program stops instead of returning a made-up result"
  kind := "error handling"
  doc := "CLBuffer.launchRaw reports a failure (too many arguments, a build error, a work-group size the device \
    does not have, no memory) with lean_panic_fn: a message on stderr, and the output buffers as they were. The \
    program goes on with them. Every launch is built on it."
  decls := [target% NumLean.CLBuffer.launchRaw, target% KernelLang.runCL32, target% KernelLang.runW32,
    target% KernelLang.runS32]

/-- An integer buffer is two unrelated things. -/
def intBufferStorage : Gap where
  id := "int-buffer-storage"
  claim := "The bytes stored for an integer array are the values the proofs say it holds"
  kind := "believed data"
  doc := "AnyBuf.ints (and u32s, u64s) takes the logical elements and the storage a device reads as independent \
    fields, and its size as a third. Every proof it asks for is about the elements. The semantics reads the \
    elements, a launch the storage."
  decls := [trusted% KernelLang.AnyBuf.ints "a constructor whose fields a launch believes",
    trusted% KernelLang.AnyBuf.u32s "a constructor whose fields a launch believes",
    trusted% KernelLang.AnyBuf.u64s "a constructor whose fields a launch believes",
    target% KernelLang.runCL32]

/-- A work-group launch assumes a shape of program that nothing checks. -/
def oneOutput : Gap where
  id := "work-group-outputs"
  claim := "A work-group program handed to the GPU has exactly one output array"
  kind := "printed code"
  doc := "WKernel.run passes one output buffer and one size; WKernel.toOpenCL prints a pointer and a size for \
    every entry of sig.outs. WKernel.launchWidth, which decides whether the printed kernel may run, does not look \
    at sig.outs."
  decls := [trusted% KernelLang.WKernel.launchWidth "decides that the printed kernel may run",
    trusted% KernelLang.WKernel.toOpenCL "prints one output per entry of sig.outs",
    target% KernelLang.runW32]

/-- The logical model of a device scalar is the host scalar. -/
def deviceScalar : Gap where
  id := "device-scalar"
  claim := "A floating-point operation on the GPU gives exactly the bits of the same operation on the CPU"
  kind := "model of the device"
  doc := "CLFloat32 is a structure around a host Float32, and every operation on it is logically the host's \\
    (CLFloat32.toHost_add, toHost_exp, …); at run time an operation on scalars that are on the device is a \\
    device kernel. IEEE 754 and OpenCL promise the same bits for + - * and comparisons, a device may promise \\
    them for / and sqrt, and nobody promises them for exp, log, sin, cos: there the host has its C library's."
  decls := [trusted% NumLean.CLFloat32 "logically the host scalar",
    target% NumLean.CLFloat32.add, target% NumLean.CLFloat32.sub, target% NumLean.CLFloat32.mul, target% NumLean.CLFloat32.div, target% NumLean.CLFloat32.neg, target% NumLean.CLFloat32.abs, target% NumLean.CLFloat32.sqrt, target% NumLean.CLFloat32.exp, target% NumLean.CLFloat32.log, target% NumLean.CLFloat32.sin, target% NumLean.CLFloat32.cos, target% NumLean.CLFloat32.tan, target% NumLean.CLFloat32.sinh, target% NumLean.CLFloat32.cosh, target% NumLean.CLFloat32.tanh, target% NumLean.CLFloat32.asin, target% NumLean.CLFloat32.acos, target% NumLean.CLFloat32.atan]

/-- The integers of the semantics have no bound; the device has 32 or 64 bits. -/
def machineIntegers : Gap where
  id := "machine-integers"
  claim := "The 32-bit or 64-bit integers chosen for a launch behave like Lean's unbounded integers, and choosing them ends"
  kind := "analysis"
  doc := "`int` is the mathematical integers. A launch picks 32-bit or 64-bit machine integers when an analysis \
    bounds every integer of the kernel (a polynomial in the numbers of the launch, else intervals), and runs the \
    semantics itself otherwise. That the analyses are sound for a machine model (Kernel.evalAtW) is proved. \
    Not proved: that the printed C is that model (the casts through the unsigned type, k_idiv, the conversions \
    to and from reals and unsigned integers, the literals), that a launch gives the analysis its true numbers, \
    the offsets and sizes the printed kernel computes outside the model, and the range rules of the primitives."
  decls := [trusted% KernelLang.Kernel.launchWidth "decides the integer width of a launch",
    target% KernelLang.Kernel.polyWidth,
    trusted% KernelLang.Kernel.intWidth "bounds, outside the proved model, the offsets and sizes the printed kernel computes",
    trusted% KernelLang.Kernel.evalAtW "the machine model the printed kernel is believed to be",
    trusted% KernelLang.Kernel.toOpenCL "prints the integer operations",
    trusted% KernelLang.Lib.u32 "a conversion printed as a C cast", trusted% KernelLang.Lib.u64 "a conversion printed as a C cast",
    trusted% KernelLang.Lib.int "a conversion printed as a C cast, with a range rule",
    trusted% KernelLang.Lib.ureal "a conversion printed as a C cast",
    target% KernelLang.runCL32]

end NumLeanNativeFalse.Gaps
