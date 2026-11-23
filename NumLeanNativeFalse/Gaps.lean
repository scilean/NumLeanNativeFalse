import NumLeanNativeFalse.Basic
import NumLeanOpenCL

/-!
# The gaps

What NumLean believes without a proof, one `Gap` each. A test attacks one of them. A new gap goes here, with
every declaration it involves, and its status (`Gap.status`): `open`, `belief` (the library documents it as a
belief that remains; the tests show where it ends), or `closed by …` (the bad input no longer elaborates or now
agrees, and its tests check that).

NumLean's host backend has **one trusted declaration**, `Host.Compiled.store`: logically the reference semantics
of one output of a launch (`Kernel.evalTensorAt`), at run time one call of the C that `@[kernel_extern]` printed
from the kernel and compiled into the C of the module that tags it. Since NumLean `689934b8` its inputs are tied to
what it trusts by construction: a `Host.Compiled` carries a `Host.Cert` (an opaque type that only trusted code
inhabits), a buffer of integers is its storage (`IntStore`), and a backend prints only the closed set of library
primitives `LibOp`. The gaps below are what is left: what the C is, who made the certificate, which integers and
which flags, and what the dispatch around the compiled kernels promises.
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

/-- A primitive made by a user had its own C text. Closed: a backend prints only `LibOp`. -/
def userPrimitive : Gap where
  id := "user-primitive"
  claim := "The C text of every primitive of a kernel computes the primitive's meaning"
  kind := "believed data"
  doc := "Before NumLean 689934b8, Expr.call took a FnSpec whose C template (prim) a user wrote and the code \
    generator printed verbatim. Now a primitive (Prim) has no text of its own: a backend prints only the closed set \
    LibOp, a Prim with lib := some op carries lib_spec : op.Means spec, and a primitive with lib := none is \
    reported by Kernel.codegenIssues, refused by @[kernel_extern] and runs the semantics on both backends."
  decls := [trusted% KernelLang.Prim "a structure; lib_spec ties its meaning to a library operation",
    trusted% KernelLang.Kernel.codegenIssues "names a primitive that no backend prints",
    target% KernelLang.Host.Compiled.store]
  status := "closed by NumLean 689934b8 (LibOp), NumLeanOpenCL 4996648"

/-- The text of every library primitive computes its meaning. -/
def libOpText : Gap where
  id := "lib-op-text"
  claim := "The C and OpenCL text of every library primitive (LibOp.tag) computes its meaning (LibOp.spec)"
  kind := "printed code"
  doc := "LibOp is the closed set of primitives a backend prints: fma, tanh, the unsigned operations (with the \
    tests that make C's division by zero and wide shifts total), the conversions between int, u32, u64 and real, \
    the literals, and the operations of small arrays of integers. Each text is a template of Codegen.primC, trusted \
    to compute LibOp.spec on every width a launch may choose, on the host and on a device."
  decls := [trusted% KernelLang.LibOp.tag "the template a backend prints",
    trusted% KernelLang.LibOp.spec "the meaning the semantics computes",
    trusted% KernelLang.Codegen.primC "prints the template of a primitive",
    target% KernelLang.Host.Compiled.store]

/-- A value of `Host.Compiled` is believed to come from the attribute. -/
def compiledProvenance : Gap where
  id := "compiled-provenance"
  claim := "Every Host.Compiled value that reaches a launch was made by @[kernel_extern] for its kernel"
  kind := "believed data"
  doc := "Host.Compiled has a field cert : Host.Cert k R call32 call64 wide, an opaque type without a constructor, \
    indexed by the kernel and the calls (NumLean 689934b8): a Compiled made by hand without a certificate does not \
    elaborate, one by choice is noncomputable. The documented belief that remains: every Host.Cert is made by \
    @[kernel_extern], i.e. no program declares an @[extern], @[implemented_by] or unsafe constant of that type of \
    its own. The attribute's own certificate certifies the kernel as the logic sees it, while the C is printed from \
    the kernel as the elaborator computes it. Since NumLean 914bfce7 the attribute refuses a kernel whose definition \
    reaches an implemented_by or extern constant (Host.Attr.runtimeHazards), except by the name of a constant \
    (ctorIdx, NumLean.FastLiterals), the root of its module (Init, Std, Lean), past a fuel of 1000000 steps, and an \
    opaque constant with an initializer, which it does not look for."
  decls := [trusted% KernelLang.Host.Compiled "a structure whose fields store believes",
    trusted% KernelLang.Host.Cert "an opaque type inhabited only by trusted code",
    trusted% KernelLang.Host.Attr.runtimeHazards "the walk that refuses kernels reaching run-time code",
    target% KernelLang.Host.Compiled.store]
  status := "belief (NumLean 689934b8: Host.Cert); the walk of 914bfce7 has four bypasses"

/-- An integer buffer was several unrelated things. Closed: it is its storage. -/
def intBufferStorage : Gap where
  id := "int-buffer-storage"
  claim := "The integers a compiled kernel reads from a buffer are the ones the semantics reads, and are inside it"
  kind := "believed data"
  doc := "Before NumLean 689934b8, AnyBuf.ints took the elements of the semantics, the storage of the C and the \
    length as independent fields. Now it takes an IntStore: the elements (IntStore.get) and the length \
    (IntStore.size) are those of the storage; Host.storesOK accepts only the storage the text reads, the device \
    only 4-byte and 8-byte storage (Ins.devStoresOK). A device storage is a Thunk of the contents with a handle \
    DevInts c indexed by them, made only by CLBuffer.devInts32/64/U32/U64; the belief of NumLeanOpenCL: a CLBuffer \
    b holds b.toBuffer."
  decls := [trusted% KernelLang.AnyBuf.ints "a constructor whose storage a launch reads",
    trusted% KernelLang.IntStore "the storage: the elements and the length of a buffer of integers",
    trusted% KernelLang.Host.storesOK "the storage kinds the host text reads",
    trusted% KernelLang.DevInts "an opaque handle of a device buffer, indexed by its contents",
    target% CLBuffer.devInts32, target% CLBuffer.devInts64, target% CLBuffer.devIntsU32, target% CLBuffer.devIntsU64,
    target% KernelLang.Host.Compiled.store]
  status := "closed by NumLean 689934b8, NumLeanOpenCL 4996648 (belief: a CLBuffer holds its toBuffer)"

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
    attribute is given (the build) and at the first launch (the program). Since NumLean 914bfce7 the analyses form \
    polynomials of bounded size only (Bound.Poly.small), so they end; the kernel that did not end answers none."
  decls := [trusted% KernelLang.Kernel.bound "computed for every kernel; nothing says it ends",
    trusted% KernelLang.Host.Plan.of "the plan of a kernel, computed at the first launch",
    trusted% KernelLang.Kernel.toHostC "prints the integer operations",
    target% KernelLang.Host.Compiled.store]
  status := "open (the analysis ends since NumLean 914bfce7)"

/-- The C of a kernel is compiled with the flags of whoever tags it. -/
def compileFlags : Gap where
  id := "compile-flags"
  claim := "The C of a kernel is compiled without contraction or reassociation of floating-point expressions"
  kind := "configuration"
  doc := "The C of a kernel lives in the C of the module that gives @[kernel_extern], so it is compiled with that \
    package's moreLeancArgs, not NumLean's. NumLean's README asks a downstream package for -mfma \
    -ffp-contract=off; the assumption of Host.Compiled.store says the C is compiled with contraction off. Since \
    NumLean 97be27ec every body starts with pragmas of clang (float_control(precise, on), fp contract(off), fp \
    reassociate(off)): they keep reassociation and signed zeros, but clang does not let a pragma turn off \
    -ffp-contract=fast (nor so -ffast-math), -ffinite-math-only still folds the tests for NaN, and GCC ignores them."
  decls := [target% KernelLang.Host.Compiled.store,
    trusted% KernelLang.Kernel.toHostC "its output is compiled with the flags of the tagging package"]
  status := "open (914bfce7: pragmas of clang, partial)"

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

/-- The tuning tables are one opaque constant whose value depends on the environment. -/
def tuningTables : Gap where
  id := "tuning-tables"
  claim := "Host.Tuning.current, one constant for the logic, has one value"
  kind := "configuration"
  doc := "The real TensorRingOps of Float32 and Float64 is a dispatch between NumLean's loops and the compiled \
    kernels, decided by Host.Tuning.current: tables read when a program starts, or when the interpreter of Lean \
    loads the library, from NUMLEAN_TUNING_HOST or NUMLEAN_TUNING. The two branches round differently, and only \
    the rounding laws are promised, so within one process nothing is contradicted. But the constant is one constant \
    for the logic and its value is chosen by the environment of each process: two modules elaborated under two \
    settings prove different values of one term by native_decide. The complex scalars, the scatter-add and the \
    copies dispatch on the same tables and are proved equal to NumLean's loops: there the bits must not move."
  decls := [trusted% KernelLang.Host.Tuning.current "an initialize: read from the environment, opaque for the logic",
    trusted% KernelLang.Host.tensorRingOpsAuto32 "the instance of Float32: a dispatch on the tables",
    trusted% KernelLang.Host.Cx.tensorRingOpsAuto32 "the code of the instance of Complex32 (@[csimp]: equal to the loops)",
    target% KernelLang.Host.Compiled.store]
  status := "open (finding of 689934b8; the owner decides)"

/-- The bytes of a float are written by `memcpy`. -/
def floatBytes : Gap where
  id := "float-bytes"
  claim := "The bytes NumLean stores for a float are the bytes of its toBits"
  kind := "attached code"
  doc := "Bytes.writeFloat and writeFloat32 are logically the little-endian bytes of x.toBits; core's toBits gives \
    one NaN for every NaN. The compiled bodies memcpy the float, which keeps the sign and the payload of a NaN. \
    NumLean documents this as a belief that remains (515d99fe: canonicalising costs 10 to 60 percent in write-bound \
    loops) and pins it in Tests/Storage/CompiledAgreement.lean; the bytes can be read back raw (Bytes.readUInt64)."
  decls := [target% Bytes.writeFloat, target% Bytes.writeFloat32, target% Bytes.readUInt64, target% Bytes.readUInt32]
  status := "belief (NumLean 515d99fe)"

/-- An element size with no law. Closed: `nUSize_eq`. -/
def elementSize : Gap where
  id := "element-size"
  claim := "The element size the compiled reads of a Buffer multiply by is the size of an element"
  kind := "believed data"
  doc := "ByteRepr.nUSize, the element size of the compiled reads and bounds tests of Buffer, was data without a law. \
    Since NumLean 515d99fe it has the law nUSize_eq : nUSize = Bytes.wordOf n, so an instance with another value \
    does not elaborate."
  decls := [trusted% ByteRepr.nUSize "a field with the law nUSize_eq",
    target% Buffer.getD, trusted% Buffer.get "compiled through ByteRepr.ureadElem, at the offset i * nUSize"]
  status := "closed by NumLean 515d99fe"

/-- A storage is believed to be in memory. -/
def storageInMemory : Gap where
  id := "storage-in-memory"
  claim := "Every storage has fewer elements than a machine word addresses"
  kind := "attached code"
  doc := "fitsWord is logically size < USize.size / 2 and at run time true, because a storage in memory is smaller. \
    ArrayType is an open class: a lawful instance can stand for a storage without memory, of any size. NumLean \
    documents this as a belief that remains (515d99fe: an exact test breaks about 50 code-generation pins)."
  decls := [target% fitsWord, trusted% ArrayType "an open class; its storage is believed to be in memory"]
  status := "belief (NumLean 515d99fe)"

/-- A loop believed to stay in its range. Closed: the run-time body tests its range. -/
def writeFlatRange : Gap where
  id := "write-flat-range"
  claim := "HasFlatRepr.writeFlat writes only the positions its logical body writes"
  kind := "attached code"
  doc := "The logical body skips a position past the block function's domain or past the storage. Before NumLean \
    515d99fe the compiled loop did not test either; now it tests j <= n and off + j <= size once per block and runs \
    the logical body otherwise."
  decls := [target% HasFlatRepr.writeFlat]
  status := "closed by NumLean 515d99fe"

/-- The tree of a lambda is compiled where `Tensor.map` is called, and the compiled folds of the maximum. -/
def mapCode : Gap where
  id := "map-code"
  claim := "The compiled code of Tensor.map, zipWith, cmap, czipWith (compiled at the call site) and of maxEntry, minEntry gives exactly the bits of the Lean function"
  kind := "printed code"
  doc := "Since NumLean 914bfce7, map_code compiles the tree that compile_map finds for the lambda of a call of \
    Tensor.map at Float32, Float64 (cmap at Complex32, Complex64) with @[kernel_extern] where it is called, and \
    registers it (Host.HasFamilyCode); maxEntry and minEntry fold with kernels of the library (Host.maxVar64, …). \
    From the floor of the tuning keys map, zip, mapMax on, the compiled code runs; the run is proved to be the Lean \
    function exactly (Host.Lemmas.toVector_mapRunFn₁, the left fold of ROps.max), through Host.Compiled.store: the C \
    printed from the tree, compiled with the flags of the calling package."
  decls := [trusted% KernelLang.Host.MapCode.compileAt "compiles the tree of a call site with @[kernel_extern]",
    trusted% KernelLang.Host.HasFamilyCode "the registry of compiled families, by instance search",
    trusted% KernelLang.Host.maxVar64 "the compiled fold of the maximum of the library",
    target% KernelLang.Host.Compiled.store]
  status := "open (new, 914bfce7)"

/-- A function that does not depend on the contents of a buffer runs on memory that is not initialised. -/
def uninitStorage : Gap where
  id := "uninit-storage"
  claim := "A function proved not to depend on the contents of a buffer gives at run time, on memory that is not initialised, its value on zeros"
  kind := "attached code"
  doc := "Buffer.withUninit m f hf (NumLean 914bfce7, Storage/Uninit.lean) is logically f of m * n zero bytes and at \
    run time f of a fresh allocation that is not written (Bytes.allocUninit). Sound when f's compiled code is its \
    logical body: the bytes, whatever they are, form some buffer of m elements, and hf says f gives the same on all. \
    A launch into a fresh output (Host.Code.runNew, ElemKernel.runFlatHost) uses it with the proof Kernel.Covers \
    that the kernel stores every entry; the C must then store every entry too."
  decls := [target% Buffer.withUninit, trusted% UninitStorage "the class of storages that run such a function",
    trusted% KernelLang.Host.Code.runNew "a launch into memory that is not initialised"]
  status := "open (new, 914bfce7)"

end NumLeanNativeFalse.Gaps
