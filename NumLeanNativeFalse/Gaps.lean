import NumLeanNativeFalse.Basic

/-!
# The gaps

What NumLean believes without a proof, one `Gap` each. A test attacks one of them. A new gap goes here, with
every declaration it involves, and its status (`Gap.status`): `open`, `belief` (the library documents it as a
belief that remains; the tests show where it ends), or `closed by …` (the bad input no longer elaborates or now
agrees, and its tests check that).

NumLean's host backend launches a kernel in one way (NumLean `4b57c87f`): the trusted declarations `Host.Jit.launchWith`,
`launchNewWith` and `launchOperandsWith` are logically the reference semantics of the kernel; at run time they call C that
NumLean prints from the kernel (`Host.Jit.text`: the body, and an entry that reads the Lean objects of the launch and
tests it). The C is compiled with a module and registered under its text, or compiled when the program runs. Before that,
`@[kernel_extern]` printed and certified the C of a kernel when a module was built; the gaps of its certificate are closed.
-/

namespace NumLeanNativeFalse.Gaps

open NumLean

/-- The C text of a kernel is the output of a printer. -/
def printedC : Gap where
  id := "printed-c"
  claim := "The C that NumLean prints for a kernel computes what the kernel means in Lean"
  kind := "printed code"
  doc := "Host.Jit.text is safe Lean that builds a string; a C compiler compiles it, and the launch runs it in place of \
    Kernel.evalTensorAt. Nothing relates the text to the semantics: the integer operations and their casts, the loops, the \
    sharing of subexpressions, the bounds tests, the literals, the calls of the C library, and the entry, which reads the \
    parameters, the buffers and the grid from the Lean objects of the launch (Host.Jit.entryPiece), are tested, not proved."
  decls := [target% KernelLang.Host.Jit.launchWith, target% KernelLang.Host.Jit.launchNewWith,
    trusted% KernelLang.Host.bodyText "its output is compiled and run",
    trusted% KernelLang.Host.Jit.entryPiece "its output reads Lean's objects and tests the launch"]

/-- A primitive made by a user had its own C text. Closed: a backend prints only `LibOp`. -/
def userPrimitive : Gap where
  id := "user-primitive"
  claim := "The C text of every primitive of a kernel computes the primitive's meaning"
  kind := "believed data"
  doc := "Before NumLean 689934b8, Expr.call took a FnSpec whose C template (prim) a user wrote and the code \
    generator printed verbatim. Now a primitive (Prim) has no text of its own: a backend prints only the closed set \
    LibOp, a Prim with lib := some op carries lib_spec : op.Means spec, and a primitive with lib := none is \
    reported by Kernel.codegenIssues, refused by kernel_precompile and runs the semantics on both backends."
  decls := [trusted% KernelLang.Prim "a structure; lib_spec ties its meaning to a library operation",
    trusted% KernelLang.Kernel.codegenIssues "names a primitive that no backend prints"]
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
    target% KernelLang.Host.Jit.launchWith]

/-- A compiled kernel was believed to come from the attribute. Closed: the attribute and its certificate are gone. -/
def compiledProvenance : Gap where
  id := "compiled-provenance"
  claim := "The code that a launch runs is the code of the kernel that it names"
  kind := "believed data"
  doc := "@[kernel_extern] printed the C of a kernel as the elaborator computed it and certified it (Host.Cert) for the kernel of \
    the logic. Where a constant of the kernel had another value in compiled code (fitsWord, @[csimp], an initializer), the two \
    were two kernels and a launch proved False. NumLean 4b57c87f deleted the attribute, Host.Compiled, Host.Cert and the walk \
    that looked for such constants: now a launch prints the kernel that it is given, when it is launched, and finds code by that \
    text (gap registered-kernels)."
  decls := [target% KernelLang.Host.Jit.launchWith, target% KernelLang.Host.Jit.launchNewWith,
    trusted% KernelLang.Host.Jit.Prepared "a kernel with the cell of its code: the cell is proved to be the one of the kernel"]
  status := "closed by NumLean 4b57c87f (@[kernel_extern] and its certificate deleted)"

/-- A module compiles the text of a kernel and registers its address. -/
def registeredKernels : Gap where
  id := "registered-kernels"
  claim := "The code that a module registers for a text of a kernel is the code of that text"
  kind := "configuration"
  doc := "kernel_precompile and @[jit_precompile] compile the pieces of the text of a kernel with the C of the module, and an \
    initializer puts the address of the entry into the table of the process under the whole text (Host.Jit.registerText). A \
    launch that prints the same text runs it. Believed: the two pieces compiled with the flags of the package, after lean.h in \
    the place of the JIT's prelude, are the text; and no unsafe code of a program registers another address."
  decls := [trusted% KernelLang.Host.Jit.registerText "unsafe: the address must be the one of the entry of the text",
    trusted% KernelLang.Host.Jit.registerEntry "compiles the pieces of the text with the module",
    trusted% KernelLang.Host.Jit.onceText "the macro that keeps one of the two copies that Lean writes of the text",
    target% KernelLang.Host.Jit.launchWith, target% KernelLang.Host.Jit.launchNewWith]

/-- The compiled code of a launch compares the objects of kernels and keeps what it made of them. -/
def kernelMemo : Gap where
  id := "kernel-memo"
  claim := "What a launch keeps of a kernel is used for equal kernels only"
  kind := "attached code"
  doc := "Prepared.ofKernelMemo and Kernel.memoNamed keep the value that they computed for an object, in a table of the runtime, and give \
    it back for an object of the same structure (c/numlean_jit.c compares the graphs of two objects: their scalars, their big \
    integers, their strings; a closure by its code and what it captured). Believed: objects that it takes for equal are equal values."
  decls := [target% KernelLang.Host.Jit.Prepared.ofKernelMemo, target% KernelLang.Kernel.memoNamed]

/-- Some kernels have no right C, and something must say so before they are launched. -/
def codegenIssues : Gap where
  id := "codegen-issues"
  claim := "A kernel that the code generator cannot print as its semantics (Kernel.codegenIssues) runs no compiled code"
  kind := "analysis"
  doc := "Kernel.codegenIssues lists what the printed code would not compute: a step that reads a shared array it stores to, a shared array of \
    bool, primitives of a user. The device asks for it (Kernel.devPlan). On the host kernel_precompile does (Host.textIssues); the JIT, which \
    serves every launch since NumLean 4b57c87f, looks for the primitives of a user only (Host.Jit.findEntry)."
  decls := [target% KernelLang.Host.Jit.launchWith, trusted% KernelLang.Host.Jit.findEntry "compiles the text of a kernel without the check"]
  status := "refuted on the host for a step that reads a shared array it stores to (Certified.SharedStep)"

/-- A launch may write into the storage of an input. -/
def inPlaceLaunch : Gap where
  id := "in-place-launch"
  claim := "A launch that stores into the buffer of an input changes no other tensor and gives the result of the launch from the old contents"
  kind := "attached code"
  doc := "Kernel.runInPlace, runAllInPlace and updateVia launch on the storage of an input when the caller proves Kernel.InPlaceAll. The \
    C writes there when nothing else holds the storage and copies it first otherwise (numlean_jit_finish, launch_one_in, \
    launch_on): that it counts the references rightly, also when the same tensor is another input of the launch, is believed. A device launch \
    stores into the buffer of an input in the same way, by OpenCL from the same printer."
  decls := [target% KernelLang.Host.Jit.launchWith, target% KernelLang.Host.Jit.launchOperandsWith]
  status := "refuted for elements of several scalars: the printed store writes the components one after the other (Certified.InPlaceStore, InPlaceMap)"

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
    target% KernelLang.Host.Jit.launchWith]
  status := "closed by NumLean 689934b8, NumLeanOpenCL 4996648 (belief: a CLBuffer holds its toBuffer)"

/-- The integers of the semantics have no bound; the C has 32 or 64 bits. -/
def machineIntegers : Gap where
  id := "machine-integers"
  claim := "The 64-bit integers of the code of a launch behave like Lean's unbounded integers, and deciding that ends"
  kind := "analysis"
  doc := "`int` is the mathematical integers. A launch runs the C with 64-bit integers when its test \
    bounds every integer of the kernel (a polynomial in the numbers of the launch), and the semantics otherwise; \
    that the test of the logic (Host.verdict) is sound is proved. Not proved: that the test that runs, C printed for each kernel \
    with one flag for every overflow, is never less safe. Not proved: that the printed C is the machine \
    model (the casts through the unsigned type, the quotient and remainder helpers, the conversions to and from \
    reals and unsigned integers, the literals), and that computing the plan ends. The plan is computed at \
    the first launch, and when a module registers the kernel. Since NumLean 914bfce7 the analyses form \
    polynomials of bounded size only (Bound.Poly.small), so they end; the kernel that did not end answers none."
  decls := [trusted% KernelLang.Kernel.bound "computed for every kernel; nothing says it ends",
    trusted% KernelLang.Host.Plan.of "the plan of a kernel, computed at the first launch",
    trusted% KernelLang.Host.Jit.entryPiece "prints the test of a launch in C",
    target% KernelLang.Host.Jit.launchWith]
  status := "open (the analysis ends since NumLean 914bfce7)"

/-- The C of a kernel is compiled by whatever compiler and flags the process or the package has. -/
def compileFlags : Gap where
  id := "compile-flags"
  claim := "The C of a kernel is compiled without contraction or reassociation of floating-point expressions"
  kind := "configuration"
  doc := "The C of a registered kernel lives in the C of the module that registers it, so it is compiled with that package's \
    moreLeancArgs; the JIT runs NUMLEAN_CC with flags of its own. The text defends itself (Dialect.hostGuards): pragmas of clang \
    against contraction and reassociation; a preprocessor error under -ffast-math, -ffinite-math-only and excess precision; a \
    probe that stops the program under flags that no macro announces (-ffp-contract=fast, -fno-signed-zeros, …) and under an FPU \
    that flushes subnormals. The elementary functions are calls of the C library whose operands and results are hidden from the \
    compiler (Dialect.hostElementary, NumLean e832bf97, fe9a4fad), so no vector library can take their place."
  decls := [target% KernelLang.Host.Jit.launchWith, target% KernelLang.Host.Jit.launchNewWith,
    trusted% KernelLang.Dialect.hostGuards "the text that refuses or detects flags",
    trusted% KernelLang.Dialect.hostElementary "hides a call of the C library from the compiler"]

/-- The text of a kernel is compiled for the widest vectors of the CPU. -/
def wideBuild : Gap where
  id := "wide-build"
  claim := "The build of a kernel for wider vectors gives the bits of the plain build, and the CPU check is right"
  kind := "configuration"
  doc := "The JIT compiles the text of a kernel under a target attribute for the widest of avx512f, avx2,fma and the default target that \
    the CPU has, and a module registers builds for the targets that it names (kernel_precompile … (target …), @[jit_precompile]). \
    Logically the builds are one. The C compiler may vectorise differently, and the CPU check is C."
  decls := [target% KernelLang.Host.Jit.cpuSupports,
    trusted% KernelLang.Host.Jit.cpuTargets "asks the CPU and the environment",
    trusted% KernelLang.Host.Jit.textOf "the target attribute around the body", target% KernelLang.Host.Jit.launchWith, target% KernelLang.Host.Jit.launchNewWith]

/-- The kernels compiled when a program runs. -/
def jit : Gap where
  id := "host-jit"
  claim := "The code that the JIT finds, compiles or loads for a kernel computes the kernel"
  kind := "printed code"
  doc := "A launch is logically Kernel.evalTensorAt; at run time the text of the kernel (Host.Jit.text), when no module registered it, is \
    compiled by NUMLEAN_CC or the clang of the toolchain, loaded with dlopen, kept in a table of the process and in a \
    directory of the user, and called with its arguments in a context array. Believed: the text computes the kernel, a \
    library whose own copy of its text is the text was compiled from it, nobody else writes the directory \
    (dirPrivate)."
  decls := [target% KernelLang.Host.Jit.launchWith, target% KernelLang.Host.Jit.launchNewWith,
    target% KernelLang.Host.Jit.Prepared.ofKernelMemo, target% KernelLang.Host.Jit.loadChecked, target% KernelLang.Host.Jit.dirPrivate, target% KernelLang.Host.Jit.push64,
    trusted% KernelLang.Host.Jit.text "its output is compiled and run",
    trusted% KernelLang.Host.Jit.fnNames "the order of the table of functions of the C side",
    trusted% KernelLang.Host.Jit.diskKey "the key of a library on the disk"]

/-- Constants of the logic whose value is a setting of the process. Closed: actions, and truncated values. -/
def processConstants : Gap where
  id := "process-constants"
  claim := "A constant of the logic has one value"
  kind := "configuration"
  doc := "kernelServed, theTarget, Par.cap and Par.l3Bytes were opaque constants (a Bool, a String, two integers) whose compiled code \
    asked the process, and two answers of native_decide were False. Now what a launch asks of the machine is an action of BaseIO, \
    or a truncated value (kernelCompiled : Trunc HasCode, Par.many : Trunc Bool, Host.machine : Trunc GemmMachine): the process \
    answers, and all values of the type are equal, so a caller must prove that its result does not depend on the answer. Believed: \
    the compiled code returns a value of the type."
  decls := [target% KernelLang.Host.Jit.kernelCompiled, target% KernelLang.Host.Par.many, target% KernelLang.Host.machineOf,
    target% KernelLang.Host.Par.threads]
  status := "closed by NumLean e71a802c (theTarget), f583e7ad (kernelServed), 4b57c87f (Par.cap, Par.l3Bytes)"

/-- The scalar functions of NumLean with code of their own. -/
def scalarCode : Gap where
  id := "scalar-code"
  claim := "The C of exactFloor, exactCeil, exactRound, fma, the fast literals and the loops of AdaptiveFloat computes their definitions"
  kind := "attached code"
  doc := "These definitions on floats have a logical body in the model of floats, or a loop with a checked bound, and other code at run \
    time: the C library, inline C, a loop whose bound is believed."
  decls := [target% Float64.exactFloor, target% Float.fma, target% FastLiterals.floatOfScientificFast, target% AdaptiveFloat.grow]

/-- The loops of the generic instances. -/
def genericLoops : Gap where
  id := "generic-loops"
  claim := "The loops of machine words behind the generic tensor operations compute their definitions, in the order of the definitions"
  kind := "attached code"
  doc := "tensorSum, tensorAxpy, …, View.extract, readBlock, readFlat are folds over indices in the logic and loops over offsets in \
    machine words at run time; the bounds and the order of the additions are believed."
  decls := [target% ArrayType.tensorSum, target% Tensor.View.extract, target% Tensor.readBlock, target% Tensor.Internal.realInner]

/-- A launch without compiled code. -/
def semanticsStop : Gap where
  id := "semantics-stop"
  claim := "A launch without compiled code stops the program or computes the semantics"
  kind := "attached code"
  doc := "runSemantics is f () in the logic. Its code computes f () with NUMLEAN_ALLOW_SEMANTICS=1 and ends the process otherwise: no \
    evaluation sees another value."
  decls := [target% KernelLang.runSemantics]

/-- The team of threads of a launch. -/
def threadPool : Gap where
  id := "thread-pool"
  claim := "A launch on a team of threads, alone or among others, gives the bits of the launch on one thread"
  kind := "attached code"
  doc := "A large launch hands ranges of its groups to c/numlean_par.c. That every group runs once, before the launch returns, \
    is part of the assumption of launchWith."
  decls := [target% KernelLang.Host.Jit.launchWith, target% KernelLang.Host.Jit.launchNewWith]

/-- A C compiler folded an elementary function of a literal. Closed: the compiler does not see the call. -/
def literalCalls : Gap where
  id := "literal-calls"
  claim := "An elementary function of a literal is, in a kernel and in compiled Lean, the value that the C library gives at run time"
  kind := "printed code"
  doc := "The semantics of exp, log, sin, cos, tanh, pow in a kernel is the function of the C library, called when the program \
    runs. clang computes the constant of a float function in double precision and rounds it, and glibc's cosf, sinf, expf, logf, \
    powf are not the rounded double functions: cos 0.85, sin 0.68 (Float32) differed in the last bit, in a precompiled kernel and in \
    compiled Lean. Since NumLean e832bf97 and 1401408e the text of a kernel hides the operands and results of every such call from \
    the compiler, and since 2808959f compiled Lean calls the C library for a constant too."
  decls := [trusted% KernelLang.Dialect.hostElementary "hides a call of the C library from the compiler",
    trusted% FastLiterals.float32OfScientificFast "an inline extern: the literal is a constant for the C compiler",
    target% KernelLang.Host.Jit.launchWith, target% KernelLang.Host.Jit.launchNewWith]
  status := "closed by NumLean e832bf97, 1401408e (kernels), 2808959f (compiled Lean)"

/-- The tuning tables were one opaque constant whose value depended on the environment. Closed: a literal. -/
def tuningTables : Gap where
  id := "tuning-tables"
  claim := "The dispatches on Host.Tuning.current do not depend on the process, and the exact ones move no bit"
  kind := "configuration"
  doc := "The real TensorRingOps of Float32 and Float64 is a dispatch between NumLean's loops and the compiled \
    kernels, decided by Host.Tuning.current. Up to NumLean 914bfce7 a program read the tables from \
    NUMLEAN_TUNING_HOST when it started, so one constant of the logic had a value per process and two modules \
    elaborated under two settings proved False. Now the tables are a literal written into the library when it is \
    built. The complex scalars, the scatter-add and the copies dispatch on the same tables and are proved equal to \
    NumLean's loops: there the bits must not move."
  decls := [trusted% KernelLang.Host.tensorRingOpsAuto32 "the instance of Float32: a dispatch on the tables",
    trusted% KernelLang.Host.Cx.tensorRingOpsAuto32 "the code of the instance of Complex32 (@[csimp]: equal to the loops)",
    target% KernelLang.Host.Jit.launchWith]
  status := "closed (the tables are a literal of the build)"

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

/-- The element-wise maps are a Lean loop or a launch. -/
def mapCode : Gap where
  id := "map-code"
  claim := "Tensor.map, zipWith, mapSum, mapMax, maxEntry and minEntry give exactly the bits of the Lean function, by the loop and by the launch"
  kind := "printed code"
  doc := "Since NumLean f583e7ad a map is a Lean loop below KernelOps.loopBelow entries and one launch from there on, of the kernel that \
    compile_map finds for the lambda (KernelOps.loopOr, which asks the truncated kernelCompiled whether there is code). Both are \
    proved to be the Lean function; the launch is the printed C."
  decls := [trusted% KernelLang.KernelOps.loopOr "chooses the loop or the launch by the size and by a truncated answer",
    target% KernelLang.Host.Jit.kernelCompiled, target% KernelLang.Host.Jit.launchWith, target% KernelLang.Host.Jit.launchNewWith]

/-- A function that does not depend on the contents of a buffer runs on memory that is not initialised. -/
def uninitStorage : Gap where
  id := "uninit-storage"
  claim := "A function proved not to depend on the contents of a buffer gives at run time, on memory that is not initialised, its value on zeros"
  kind := "attached code"
  doc := "Buffer.withUninit m f hf (NumLean 914bfce7, Storage/Uninit.lean) is logically f of m * n zero bytes and at \
    run time f of a fresh allocation that is not written (Bytes.allocUninit). Sound when f's compiled code is its \
    logical body: the bytes, whatever they are, form some buffer of m elements, and hf says f gives the same on all. \
    A launch into a fresh output with the proof Kernel.Covers that the kernel stores every entry (Kernel.runNewCovered, so \
    ElemKernel.runFlat) gets an output that is not written either; the C must then store every entry too."
  decls := [target% Buffer.withUninit, trusted% UninitStorage "the class of storages that run such a function",
    target% KernelLang.Host.Jit.launchNewWith]
  status := "open"

end NumLeanNativeFalse.Gaps
