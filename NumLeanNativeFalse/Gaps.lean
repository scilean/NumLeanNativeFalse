import NumLeanNativeFalse.Basic

/-!
# The gaps

What NumLean believes without a proof, one `Gap` each. A test attacks one of them. A new gap goes here, with
every declaration it involves.

NumLean's host backend has **one trusted declaration**, `Host.Compiled.store`: logically the reference semantics
of one output of a launch (`Kernel.evalTensorAt`), at run time one call of the C that `@[kernel_extern]` printed
from the kernel and compiled into the C of the module that tags it. Its docstring states the assumption. The
gaps below are the ways that assumption can fail: what the C is, who made the value it is called with, what
buffers it is handed, which integers it uses, how it was compiled.
-/

namespace NumLeanNativeFalse.Gaps

open NumLean

/-- The C text of a kernel is the output of a printer. -/
def printedC : Gap where
  id := "printed-c"
  claim := "The C that @[kernel_extern] prints for a kernel, compiled with NumLean's flags, computes what the kernel means in Lean"
  kind := "printed code"
  doc := "Kernel.toHostC is safe Lean that builds a string; the C compiler compiles it into the module, and \
    Host.Compiled.store runs it in place of Kernel.evalTensorAt. Nothing relates the text to the semantics: \
    the integer operations and their casts, the loops, the sharing of subexpressions, the bounds tests, the \
    literals, the calls of the C library and the binding of the arguments (Host/Args.lean) are tested, not proved."
  decls := [target% KernelLang.Host.Compiled.store,
    trusted% KernelLang.Kernel.toHostC "its output is compiled into the module and run",
    trusted% KernelLang.Host.externText "the text of the extern around the kernel",
    trusted% KernelLang.Host.bufReal "reads the arguments of the C from a launch"]

/-- The C text of a primitive is believed to compute its meaning. -/
def userPrimitive : Gap where
  id := "user-primitive"
  claim := "The C text of every primitive of a kernel computes the primitive's meaning"
  kind := "believed data"
  doc := "Expr.call takes a FnSpec: a name, a meaning (spec) and a C template (prim) that the code generator \
    prints verbatim (Codegen.primC). NumLean lists the text of every primitive as trusted; FnSpec is a structure \
    with public fields, so the trust extends to any primitive anyone makes, and the attribute accepts any text \
    without the character #."
  decls := [trusted% KernelLang.FnSpec "a structure whose C text the code generator prints verbatim",
    trusted% KernelLang.Codegen.primC "prints the template of a primitive",
    target% KernelLang.Host.Compiled.store]

/-- A value of `Host.Compiled` is believed to come from the attribute. -/
def compiledProvenance : Gap where
  id := "compiled-provenance"
  claim := "Every Host.Compiled value that reaches a launch was made by @[kernel_extern] for its kernel"
  kind := "believed data"
  doc := "Host.Compiled is a structure with public fields. Its docstring says it is to be made by the attribute \
    only, and Host.Compiled.store trusts its fields call32 and call64 to be the C of the field k; no field \
    carries a proof of that. Any function of the right type can stand in for the compiled code."
  decls := [trusted% KernelLang.Host.Compiled "a structure whose fields store believes",
    target% KernelLang.Host.Compiled.store]

/-- An integer buffer is several unrelated things. -/
def intBufferStorage : Gap where
  id := "int-buffer-storage"
  claim := "The integers a compiled kernel reads from a buffer are the ones the semantics reads, and are inside it"
  kind := "believed data"
  doc := "AnyBuf.ints (and u32s, u64s) takes the elements that the semantics reads (a function), the storage \
    that the C reads (an IntStore) and the number of elements as independent fields; every proof it asks for \
    is about the elements. Host.storesOK, the test of a launch, checks only that the storage has the right \
    type of integers, not its contents or its length; the bounds analysis believes the number of elements."
  decls := [trusted% KernelLang.AnyBuf.ints "a constructor whose fields a launch believes",
    trusted% KernelLang.AnyBuf.u32s "a constructor whose fields a launch believes",
    trusted% KernelLang.AnyBuf.u64s "a constructor whose fields a launch believes",
    trusted% KernelLang.Host.storesOK "checks the type of the storage, not its contents",
    target% KernelLang.Host.Compiled.store]

/-- The integers of the semantics have no bound; the C has 32 or 64 bits. -/
def machineIntegers : Gap where
  id := "machine-integers"
  claim := "The 32-bit or 64-bit integers chosen for a launch behave like Lean's unbounded integers, and choosing them ends"
  kind := "analysis"
  doc := "`int` is the mathematical integers. A launch runs the C with machine integers when the test of its plan \
    bounds every integer of the kernel (a polynomial in the numbers of the launch), and the semantics otherwise; \
    that this test is sound is proved (Host.Lemmas.test_sound). Not proved: that the printed C is the machine \
    model (the casts through the unsigned type, the quotient and remainder helpers, the conversions to and from \
    reals and unsigned integers, the literals), and that computing the plan ends. The plan is computed when the \
    attribute is given (the build) and at the first launch (the program)."
  decls := [trusted% KernelLang.Kernel.bound "computed for every kernel; nothing says it ends",
    trusted% KernelLang.Host.Plan.of "the plan of a kernel, computed at the first launch",
    trusted% KernelLang.Kernel.toHostC "prints the integer operations",
    target% KernelLang.Host.Compiled.store]

/-- The C of a kernel is compiled with the flags of whoever tags it. -/
def compileFlags : Gap where
  id := "compile-flags"
  claim := "The C of a kernel is compiled without contraction or reassociation of floating-point expressions"
  kind := "configuration"
  doc := "The C of a kernel lives in the C of the module that gives @[kernel_extern], so it is compiled with that \
    package's moreLeancArgs, not NumLean's. NumLean's README asks a downstream package for -mfma \
    -ffp-contract=off; the assumption of Host.Compiled.store says the C is compiled with contraction off. Nothing \
    checks the flags: a package that adds -ffast-math or -ffp-contract=fast gets other bits."
  decls := [target% KernelLang.Host.Compiled.store,
    trusted% KernelLang.Kernel.toHostC "its output is compiled with the flags of the tagging package"]

/-- A kernel can have a second build for wider vectors, chosen at run time. -/
def wideBuild : Gap where
  id := "wide-build"
  claim := "The build of a kernel for wider vectors gives the bits of the plain build, and the CPU check is right"
  kind := "configuration"
  doc := "@[kernel_extern (wide := \"avx512f\")] compiles the same text a second time under a target attribute \
    (Host.pushTarget) and a launch runs it when Host.cpuSupports says the CPU has the target. Logically the two \
    builds are one: store does not distinguish them. The C compiler may vectorise differently, and the CPU \
    check is C."
  decls := [trusted% KernelLang.Host.pushTarget "a target attribute around the second build",
    trusted% KernelLang.Host.cpuSupports "asks the CPU, in C",
    target% KernelLang.Host.Compiled.store]

/-- The bytes of a float are written by `memcpy`. -/
def floatBytes : Gap where
  id := "float-bytes"
  claim := "The bytes NumLean stores for a float are the bytes of its toBits"
  kind := "attached code"
  doc := "Bytes.writeFloat and writeFloat32 are logically the little-endian bytes of x.toBits; core's toBits gives \
    one NaN for every NaN. The compiled bodies memcpy the float, which keeps the sign and the payload of a NaN. \
    The docstring says the logic canonicalises and the run time does not; the bytes can be read back raw \
    (Bytes.readUInt64, ByteArray.get)."
  decls := [target% Bytes.writeFloat, target% Bytes.writeFloat32, target% Bytes.readUInt64, target% Bytes.readUInt32]

/-- An element size with no law. -/
def elementSize : Gap where
  id := "element-size"
  claim := "The element size the compiled reads of a Buffer multiply by is the size of an element"
  kind := "believed data"
  doc := "ByteRepr has a field nUSize, the size of an element as a machine word, which the compiled reads and \
    bounds tests of Buffer use. Its docstring: data with no law; instances keep the default. Nothing checks it."
  decls := [trusted% ByteRepr.nUSize "a field without a law that compiled code believes",
    target% Buffer.getD, trusted% Buffer.get "compiled through ByteRepr.ureadElem, at the offset i * nUSize"]

/-- A storage is believed to be in memory. -/
def storageInMemory : Gap where
  id := "storage-in-memory"
  claim := "Every storage has fewer elements than a machine word addresses"
  kind := "attached code"
  doc := "fitsWord is logically size < USize.size / 2 and at run time true, because a storage in memory is smaller. \
    ArrayType is an open class: a lawful instance can stand for a storage without memory, of any size. The \
    compiled reads of tensors (Tensor.getImpl, readBlock, the strided loops) compute offsets in USize under the \
    same belief."
  decls := [target% fitsWord, trusted% ArrayType "an open class; its storage is believed to be in memory"]

/-- A loop believed to stay in its range. -/
def writeFlatRange : Gap where
  id := "write-flat-range"
  claim := "HasFlatRepr.writeFlat writes only the positions its logical body writes"
  kind := "attached code"
  doc := "The logical body skips a position past the block function's domain or past the storage; the compiled \
    loop (writeFlatImpl) does not test either, because its callers stay in range. The definition is public."
  decls := [target% HasFlatRepr.writeFlat]

end NumLeanNativeFalse.Gaps
