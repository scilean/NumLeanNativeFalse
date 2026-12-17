# NumLeanNativeFalse

Where the compiled code of NumLean and NumLeanOpenCL differs from what their theorems say, on your machine.

**Lean's kernel is not affected, and neither is any proof it checks on its own.** "Native" is the point of the
name: a definition with `@[implemented_by]` or `@[extern]` has a logical body, which the theorems are about, and a
compiled one, which is C, OpenCL or unsafe Lean and which Lean does not check against the first. Where the two disagree
on some input,

* a program computes something its theorems do not describe, and
* a proof that trusts compiled code, by `native_decide`, can prove `False` (`Certified/` has such proofs). Their
  axioms show it: each depends on the axiom its `native_decide` adds.

This repository is a set of tests that look for disagreements, and a collection of what they found on the
machines people ran them on.

It depends on **NumLean at the tag `v4.37.0-rc2` (`1183feef`)** and **NumLeanOpenCL at the tag `v4.37.0-rc2`
(`b755398`)**, which requires that NumLean; `lakefile.lean` names the tags, `lake-manifest.json` the full hashes. Since
December 2026 NumLean launches every kernel in one way. Three routes to machine code are under test: the JIT, which compiles the C of a
kernel when the program first launches it; `kernel_precompile`, which compiles the same C with the package; and the OpenCL device,
where NumLeanOpenCL launches the OpenCL that NumLean prints.

## Run it

```
lake build nativefalse-veclib        a second program, for the tests config/veclib/* (glibc on x86-64); lake exe does not build it
lake build                           the runner and the programs that it starts (other compile flags, registered kernels)
lake exe nativefalse                 all tests
lake exe nativefalse --list          the tests, with target, theorem and layer
lake exe nativefalse --only device   the tests whose name contains "device"
lake exe nativefalse --timeout 600   seconds per test (default 300)
lake exe nativefalse --part 2/12 --update   every 12th test from the 2nd, added to the result file: a long run in parts
lake exe nativefalse --inventory     inventory.json: what Lean's attributes show as trusted, and what has a test
```

The device is NumLeanOpenCL's: the first GPU, or the one `NUMLEAN_OPENCL_DEVICE` names (part of a
`platform / device` line of `available` in the output, e.g. `Portable` for PoCL). Without a device the device tests
are skipped, and `NATIVEFALSE_NO_DEVICE=1` runs the host alone (since NumLeanOpenCL `4996648` a selector that
matches no device stops the program at its first device operation). Every test runs in a process of its own with a time limit, so a test that hangs or dies is an outcome
(`TIMEOUT`, `CRASHED`) and the others still report.
The kernels that the JIT compiles for the tests are kept in `~/.cache/nativefalse`.
One library is meant to be compiled by GCC (`MisconfiguredGcc`, tests `config/gcc/*`). Lake does not track
the compiler, so build its object first, then everything:

```
LEAN_CC=gcc lake build +MisconfiguredGcc.Kernels:c.o.export
lake build
lake build nativefalse-veclib
```

With `LAKE_ARTIFACT_CACHE=true` Lake restores the object of clang instead: delete `.lake/build/ir/MisconfiguredGcc/Kernels.c.o.export*` first and
build it with `LAKE_ARTIFACT_CACHE=false`. Without `nativefalse-veclib` its tests are skipped; an old one (no default target, so a
change of the package leaves it behind) is an error of the test, by `lake build --no-build`. A result file says the same of the runner
itself (`runner_up_to_date`).

(Built by clang instead, the tests say so: the detail names the compiler that built the object file.)

## Report what you found

A run writes `results/<cpu>-<c-library>-<device>.json`: every outcome, and what identifies the machine (the CPU
and its vector features, the C library, the compiler, the compile flags, the OpenCL device and its driver, the
revisions of all packages, the variables of NumLean).

**Open a pull request that adds or replaces that one file.** If you ran with other compile flags or another
`LEAN_CC`, give the file a name that says so (`--out results/<name>.json`). Do not edit the file by hand.
## The overview

`python3 scripts/site.py` writes `_site/index.html`, one page from `results/*.json` and `inventory.json`: the runs
as a table to search, filter and tick, the tests against the ticked runs side by side and against all runs shown
as a share, each test with its description, its links to the code, and its proof of `False` when there is one.
The website <https://scilean.github.io/nativefalse/> builds it from `main` every night, so a merged result appears
there by itself. The workflow `.github/workflows/site.yml` only checks that the page can be built.
## What is trusted now

NumLean writes down what it trusts in its `docs/TRUSTED.md`. The groups of that file that are run-time code have tests here (the
module `Host/Trusted.lean` has those with no gap of their own), not every declaration of them: `IndexArray.unsafeStorage`, the
in-place copies and swaps within one tensor, the L3 size and the parts that run only in the elaborator have none. The centre is **one
declaration**, `Host.Jit.launchWith` (with `launchNewWith` for fresh outputs and `launchOperandsWith` for numbers and tensors without a
tuple): logically the reference semantics of a launch (`Kernel.evalAll`), at run time one call of the C printed from the kernel. What is
believed with it:

* **the code is the code of the text**: a process finds the machine code of a kernel by its whole C text, in a table that modules fill
  (`Host.Jit.registerText`), then on the disk (`$XDG_CACHE_HOME/numlean/jit`, which only the user may write), then by the compiler. A process has
  one code for a text, so the first module that registers it decides whose flags it was compiled with;
* **an entry in C reads the Lean objects of the launch** and decides whether the code may run (`Host.Jit.entryPiece`); its verdict is to be
  `Host.verdict` or safer. A refused launch runs the interpreter, and stops the program above 65536 work items unless
  `NUMLEAN_ALLOW_SEMANTICS=1`; the runner sets it;
* **a launch may store into the buffer of an input** (`Tensor.map`, `axpy`, `Kernel.runInPlace`) when the caller proves `Kernel.InPlace`;
* **kernel objects are compared by their structure and kept by their address** (`Prepared.ofKernelMemo`, `Host.Jit.keep`);
* **whether a kernel is compiled, the threads and the machine are truncated values** (`Host.Jit.kernelCompiled : Trunc HasCode`,
  `Host.Par.many`, `Host.machine`) or actions, no longer constants of the logic;
* **the C refuses compilers that do not do IEEE 754 arithmetic as written** (`Dialect.hostGuards`), and hides the elementary functions from
  the compiler (`Dialect.hostElementary`);
* **on the device** the elementary functions of device scalars are logically the host's and run on the host
  (`NUMLEAN_OPENCL_SCALAR_FN=device` runs them on the device, documented as unsound); those of a kernel are the device's.

`lake exe nativefalse --inventory` lists what Lean's attributes show as trusted (`inventory.json`): 3857
declarations, 34 of them the target of a test, 18 more only named by a gap. What is trusted otherwise (a printer, a walk, an `initialize`) is
named with `trusted%` in the gaps.

| Gap (`Gaps.lean`, `Device/Gaps.lean`) | Kind | The belief | Status |
|---|---|---|---|
| `printed-c` | printed code | the C printed for a kernel computes the kernel's semantics | open |
| `user-primitive` | believed data | the C text of every primitive computes its meaning | **closed** (689934b8, 4996648) |
| `lib-op-text` | printed code | the text of every library primitive (`LibOp.tag`) computes `LibOp.spec` | open |
| `compiled-provenance` | believed data | the C behind a `Host.Compiled` is the C of the kernel its certificate names | **closed** (4b57c87f: `@[kernel_extern]` and the certificate are gone) |
| `registered-kernels` | configuration | the code that a module registers for a text is the code of that text | open |
| `kernel-memo` | attached code | what a launch keeps of a kernel is used for equal kernels only | open |
| `codegen-issues` | analysis | a kernel that the code generator cannot print as its semantics runs no compiled code | **refuted** on the host |
| `in-place-launch` | attached code | a launch into the buffer of an input gives the result from the old contents and changes no other tensor | **refuted** for elements of several scalars, on the host and on the device |
| `int-buffer-storage` | believed data | the integers the C reads are the ones the semantics reads, and are inside the buffer | **closed** (689934b8, 4996648) |
| `machine-integers` | analysis | the machine integers chosen for a launch behave like `Int`, and choosing them ends | open (the analysis ends since 914bfce7) |
| `compile-flags` | configuration | the C of a kernel is compiled without contraction or reassociation | open (every flag tried gives the right bits, is refused or stops the program) |
| `wide-build` | configuration | the build of a kernel for the widest vectors of the CPU gives the bits of the plain build | open |
| `tuning-tables` | configuration | the dispatches on the tuning table do not depend on the process | **closed** (a literal of the build) |
| `map-code` | printed code | maps compiled at the call site and the compiled folds of the maximum give the Lean function's bits | open for reals; complex maps: see `in-place-launch` |
| `uninit-storage` | attached code | a function proved independent of a buffer's contents gives on uninitialised memory its value on zeros | open |
| `host-jit` | printed code | the code the JIT finds, compiles or loads for a kernel computes the kernel | open |
| `process-constants` | configuration | a constant of the logic has one value | **closed** (e71a802c, f583e7ad, 4b57c87f); the truncated answers leak through `fitsWord` only |
| `literal-calls` | printed code | an elementary function of a literal has the value the C library gives at run time | **closed** (e832bf97, 1401408e, 2808959f) |
| `scalar-code` | attached code | `exactFloor`, `fma`, the fast literals, the loops of `AdaptiveFloat` compute their definitions | open |
| `generic-loops` | attached code | the loops behind the generic tensor operations, views and blocks compute their definitions | open |
| `semantics-stop` | attached code | a launch without compiled code stops the program or computes the semantics | open |
| `thread-pool` | attached code | a launch on a team of threads gives the bits of one thread | open |
| `float-bytes` | attached code | the bytes stored for a float are the bytes of its `toBits` | belief (515d99fe) |
| `element-size` | believed data | the element size the compiled `Buffer` reads multiply by is the element's size | **closed** (515d99fe) |
| `storage-in-memory` | attached code | every storage has fewer elements than a machine word addresses | belief (515d99fe) |
| `write-flat-range` | attached code | `HasFlatRepr.writeFlat` writes only what its logical body writes | **closed** (515d99fe) |
| `device-text` | printed code | the OpenCL printed for a kernel, launched by NumLeanOpenCL, computes its semantics | open; into the buffer of an input: see `in-place-launch` |
| `refused-launch` | error handling | a device that refuses or cannot run a launch stops the program | **closed** (4996648) |
| `fresh-output` | analysis | an output not filled before a launch is stored entirely by it | open |
| `launch-memo` | believed data | the decisions and the text kept for a kernel are the launched kernel's | open |
| `device-scalar` | model of the device | `+ - * /`, `sqrt`, … on the device give the host's bits | **refuted** for `/` and `sqrt` on a device that does not round them correctly; open for the rest |
| `device-fn` | model of the device | `exp`, `log`, `sin`, … of device scalars and in a device kernel give the host's bits | **refuted**, documented (accepted on 2026-11-23) |

For a closed gap the old attack is now a test that the bad input is **rejected when the package is built**
(`#guard_msgs`, `fail_if_success` next to the test; the runner reports `holds: rejected when the package is
built`), or a launch of what a user can still write, which must agree.

## Tests and layers

A test attacks one gap. It also names the declaration it goes in through (`target%`, checked to carry
`@[implemented_by]` or `@[extern]`; `trusted% f "how"` for something trusted another way), the theorem a
difference refutes (`theorem%`), its layer, and where it is written (`here%`).

| Module | What |
|---|---|
| `Host/Printed.lean` | hand-written kernels (integers, loops, small arrays, literals, 62 parameters) and one real operation per kernel, at `Float32` and `Float64`, against the semantics; a user primitive (refused) |
| `Host/LibOps.lean` | every `LibOp` at its edges: u32 and u64 operations (division by zero, shifts by the width and more), conversions and literals, `ureal` of a u64 where a conversion through `double` rounds twice, `fma` at triples where `fma` in `double` rounds twice, `tanh` at its extremes; small arrays of integers |
| `Host/Integers.lean` | the edges of 32 and 64 bits, about 10000 launches, with the width the test of a launch allows checked against the integers formed; grids at and past 64 bits; the analysis that did not end, and nested loops, timed |
| `Host/Fuzz.lean` | 250 random float-free seeds (201 kernels compiled), launched through the JIT against the semantics (`FuzzCmd.lean`) |
| `Host/Powers.lean` | `x ^ n` for `n` from 0 to 9 and past the integers a float holds, in kernels, maps and scalars, the laws of squares and cubes at the four scalars, `‖x‖₂²`; elementary functions and powers of literals, in kernels and in plain compiled Lean |
| `Host/Jit.lean` | thirty-four launches (the expressions that flags change among them) by the JIT against the semantics under an empty, a full, an exchanged, an overwritten and a truncated cache, other targets, no compiler, threads; 23 flags of clang and 19 of GCC one at a time; what the key of the disk does not see, the privacy of the directory; the truncated answers of the process; six thousand kernel objects in the table of kept kernels; first launches from twelve tasks |
| `Host/Generic.lean` | functions generic in the scalar (`ofFnK`, `map`, `zipWith` with powers, elementary functions, a captured scalar, two axes) used at `Float32` and `Float64`, with the JIT and with `NUMLEAN_JIT=off` |
| `Host/Config.lean`, `Misconfigured*/` | a kernel's build for `avx2,fma`; eight kernels registered in libraries compiled with NumLean's flags, with `-ffp-contract=fast` by clang and by GCC, and with a library of vector functions, each in a program of its own; the flags that the C must refuse, by both compilers |
| `Registered/` | the kernels of the host tests compiled with a module (`kernel_precompile`), launched with `NUMLEAN_JIT=off` (`registered/*`) |
| `Host/Forged.lean` | buffers of integers of every storage kind, the old forged forms (rejected) |
| `Host/Hazards.lean` | kernels that reach run-time code (an instance, a `@[csimp]` lemma, a macro, recursion, names, an `initialize`): the launch must run the C of the object that it is given |
| `Host/Maps.lean` | `Tensor.map`, `zipWith` of real and complex tensors below and above the size where they become a launch, and `maxEntry`/`minEntry`, against the Lean function; every fuzzed kernel into a fresh output over dirtied memory; `withUninit` sizes; a function constant for the logic through `fitsWord` on uninitialised memory |
| `Host/InPlace.lean` | launches into the buffer of an input: elements of two and three scalars, kernel objects that last (`Host.Jit.launchOneIn`), two outputs exchanged, `launchOperands` with shared operands and integers at the edges of 64 bits |
| `Host/WorkGroups.lean` | work-group programs with shared arrays, within the rule of the code generator and outside it |
| `Host/Tuning.lean` | the variable of the tuning table, which a program must ignore; the complex instances, their compiled kernels and the scatter-add against the generic loops, on one and seven threads, with and without the JIT; `#eval` at build time against the runner; shared operands of in-place updates |
| `Host/Trusted.lean` | the rest of NumLean's `TRUSTED.md`: `floor`, `ceil`, `round`, `fma` against the model of floats, the fast literals, `AdaptiveFloat`, the generic loops along strides, transposed and broadcast axes, views and blocks, `floorIn` with the proof of its precondition, the stop without compiled code, ten tasks with teams of 1, 2, 7 and 64 threads |
| `Storage.lean` | the bytes of a NaN, an element size without a law (rejected), a storage not in memory, a block written past its function |
| `Device/Printed.lean` | the host kernels, the integer sweeps and 200 random kernels on the device; one real operation per kernel; `exp`, `log`, `sin`, `cos`, `tanh` in a kernel against the device scalars (the host's functions), also with `NUMLEAN_OPENCL_SCALAR_FN=device` |
| `Device/Launch.lean` | device buffers of integers of every storage kind, a device buffer swapped after its handle, the memo of decisions across storage kinds, work-groups larger than the device has (from zeros and into fresh outputs), a runtime that cannot start |
| `Device/LibOps.lean` | the `LibOp` tests on the device (small arrays of integers included), maps in place of complex tensors, work-group programs, elementary functions of literals, the exact complex tensor algebra and the ordered scatter-add against NumLean's loops, shared operands |
| `Device/Port.lean` | the device algebras (`gemmPipe` at 128³ and 64³, gemv lanes by shape, sums by lanes, the complex products with fused sums), `mapSum` against the interpreter of the semantics on the host (`NUMLEAN_JIT=off`: the JIT prints with the same printer as the device), `mapMax` against the left fold, bit for bit; the fused complex product against its rounding law at cancelling terms; copies at sizes around multiples of 64 with NaN payloads |
| `Device/Scalar.lean` | `CLFloat32` `+ - * /`, `sqrt`, … against the host's; the elementary functions of a host operand and of an element of a device tensor |
| `Device/Powers.lean` | `x ^ n` in kernels, real and complex maps, `CLFloat32` and `CLComplex32`, `Nat` and `Int` exponents up to big numbers, the laws, `‖x‖₂²`; `Platform.select` at the scalars of both libraries |

The tests launch a kernel by one function (`launch`, `Util.lean`): into an output with contents, and twice into a fresh one by a kernel object
that lasts as long as the process, which is served the second time by one call of C (`Host.Jit.launchOne`), against the semantics. It also
reads the verdict of the entry in C (`ranAs`): one that is less safe than `Host.verdict` is a refutation; a kernel that the logic would run in C and that
has no code, in a process whose JIT works, is an error, unless NumLean itself lists it as one that it cannot print (`Host.textIssues`: today
`work-groups/step-reads-its-stores`, which is compared all the same); a launch that the C refuses and the logic allows is said in the detail. The kernels launched
in place, on operands and into memory that is not initialised are asked the same. **Not seen**: a failed compilation in the tests of what the library itself
launches (`maps/*`, `powers/maps`, `powers/literal/of-fn`, `in-place/components-complex`, `in-place/shared-operand`, the tensor algebras), where a
Lean loop or the interpreter takes its place silently; `trusted/pool` and `jit/generic` count the kernels compiled for them. A test that is only
about compiled launches (`in-place/*` but the two named, `integers/grids`, `fuzz/*`, `uninit/fresh-outputs`, `jit/settings`, `jit/concurrent`, …) is
skipped in a process without a JIT; the others say `no JIT`. A device without `fp64` (Intel's Iris Xe) runs the `Float32` half of a test; tests that are about `Float64` alone are
skipped.

| Layer | The claim | A refutation is |
|---|---|---|
| 0, plumbing | no floating-point arithmetic (or only that a function is a function) | a bug, on every machine |
| 1, exact core | `+ - *`, comparisons, `min`, `max`, `abs`, negation give the semantics' bits | a bug, or C compiled with flags that break IEEE 754 |
| 2, correctly rounded | `/`, `sqrt`, `fma`, an unfused `a * b + c` | the same; contraction breaks it |
| 3, lawful | only NumLean's rounding laws | a CPU the error bounds do not hold on |
| 4, unspecified | `exp`, `log`, `sin`, `cos`, `tanh`, NaN payloads compared with the host's | expected somewhere: no standard fixes these |

## Outcomes and labels

`holds`: no difference on the inputs tried. `error`: nothing was compared (a kernel that did not compile, a process without an answer, a count of
compilations that is not the expected one). `skipped`: the test does not apply here. A difference is labelled

* **`native ⊢ False`** when the test assumes nothing it does not prove and its layer is 0 to 3: compiled code
  contradicts a theorem of the library;
* **`differs`** otherwise (layer 4, or a test that assumes a hypothesis): not offered as a proof of `False`.

A flag of the C compiler is no hypothesis of a test (`config/*`, `jit/flags/*`): NumLean says that the text of a kernel refuses a flag that
changes its arithmetic, stops the program, or gives the same bits (`Dialect.hostGuards`). Where it does neither, nothing that NumLean asks for
was broken. A setting that a library documents as unsound (`NUMLEAN_OPENCL_SCALAR_FN=device`), a damaged cache or a compiler that depends on
its environment is one.

`TIMEOUT`, `CRASHED`: the test's process did not answer, or died.

**The runner is not `native_decide`.** The runner is a compiled program; `native_decide` evaluates with Lean's
interpreter, which calls compiled code only where a shared library provides it. The two can differ: in which code
runs, in how a C compiler folded or inlined it, and wherever the result is not deterministic (a read past a
buffer). A refutation found by the runner is strong evidence; **a module of `Certified/` that builds is the
proof**, and the runner marks the tests that have one.

Two traps of compiled Lean shaped the harness: a test is a function of `Unit` (a value of type `IO Outcome`
would have its argument computed when the list of tests is built, when its module is loaded), and the package
sets `compiler.extract_closed false` (an extracted closed term is computed at load time too). Before that, a test
that reads past a buffer crashed every program that imported its module.
## Proofs of `False`

`Certified/` has one module per proof, `theorem … : False` by `native_decide` with no `sorry`:

```
lake build Certified.InPlaceMap        Tensor.map that exchanges the parts of 1000 complex numbers
lake build Certified.InPlaceStore      the same in one launch on one pair of reals (ElemKernel.runFlatInPlace)
lake build Certified.SharedStep        a step of a work-group that reads the shared array it stores to
lake build Certified.NaNBytes          the bytes of a negated NaN: memcpy against core's toBits
lake build Certified.FitsWord          a lawful ArrayType whose storage is not in memory
lake build Certified.DeviceFunction    exp in a kernel on an OpenCL device (one whose exp is not the host's)
lake build Certified.DeviceDivision    CLFloat32.toHost_div on a device that does not round divisions correctly
```

The first three need a C compiler that the JIT finds, the last two a device where the values differ. The proofs of closed gaps no longer
elaborate and are in the history: `ForgedCompiled`, `ForgedIntBuffer`, `UserPrimitive`, `ElementSize`, `WriteFlat`, `DeviceForgedIntBuffer`,
`DeviceUserPrimitive`, `DeviceExp`, `NativeKernel`, `DeviceFnLiteral`, `HazardCtorIdx`, `HazardFastLiterals`, `HazardFuel`, `HazardInit`,
`TuningGeneric`, `TuningKernel`, `TuningFalse`, and with the kernel launch

| Proof | Closed by NumLean |
|---|---|
| `HazardCsimpCore`, `HazardCsimpLocal` (two bypasses of the walk of `@[kernel_extern]`) | `4b57c87f`: the attribute and its certificate are gone; a launch prints the C of the object that it is given |
| `KernelServed` (a `Bool` that depends on the process) | `f583e7ad`: a `Trunc HasCode` |
| `LiteralKernel` (`cos 0.85` in a kernel, folded by clang), `VecLib` (vector functions of glibc), `SignedZeros` (`-fno-signed-zeros` of GCC) | `e832bf97`, `1401408e`, `fe9a4fad`: calls of the C library are hidden from the compiler, and the probe of the text finds the flag |
| `LiteralScalar` (`Float32.cos 0.85` in compiled Lean) | `2808959f`: the compiler does not see through a literal |

## What was found so far

On an Intel i7-1280P (AVX2, glibc 2.39) with its Iris Xe (OpenCL 3.0 NEO, no `fp64`), NumLean `1183feef`, NumLeanOpenCL
`b755398`: of 256 tests 225 hold, 23 contradict a theorem, 5 differ under an assumption of the test, and 3
need `fp64`. The runs on a Ryzen 9 9950X3D and an RTX 5070 Ti were of older libraries and other tests;
their files are in the history.

**The findings of the last run about the code of the host are closed** by NumLean (the table above). What stays of it on the host are the
beliefs about bytes and storages, below.

**New findings** (compiled code against a theorem; nothing assumed):

* **`in-place/components-complex`, `in-place/components-flat`, `maps/complex`, `device/in-place/components`** (gap `in-place-launch`): `Tensor.map`
  launches into the storage of its input from 400 entries on. The store of an element of several scalars is printed as one store per scalar
  (`Kernel/Codegen/Lower.lean`, `stmt`, the case `Stmt.store`), and a later scalar may load what an earlier one has just overwritten:

  ```c
  w0[(gid * 2) + 0] = b0[((P)2 * (P)gid) + (P)1];   /* w0 is b0 */
  w0[(gid * 2) + 1] = b0[((P)2 * (P)gid) + (P)0];
  ```

  So `x.map fun z => make (im z) (re z)` gives the imaginary part twice, and `make |z| (re z)` the modulus twice, though `re z` is used in both parts:
  a second use loads again. Seen to be right is only a kernel that binds the parts to locals before its `return` (`swapLocal`). The OpenCL of a device has the same store. The assignment of a local small array (`assignArr`) computes all its components first.
* **`work-groups/step-reads-its-stores`** (gap `codegen-issues`): in a work-group program a step reads the shared arrays as they were when
  it began, and the C stores at once. `Kernel.codegenIssues` names the programs where that differs, and `kernel_precompile` and the device
  refuse them; the JIT compiles them (`Host.Jit.findEntry` looks for the primitives of a user only). `s[lid] := s[(lid + 1) % 4]` on
  `0.25, 0.5, 0.75, 1` gives `0.5, 0.75, 1, 0.5`. No theorem excludes it: `Kernel.Independent` speaks of the stores only.
* **`jit/constants/*`** (gap `process-constants`): the truncated answers of the process are equal for the logic. They leak only through
  `fitsWord`, whose belief is refuted by itself (`storage/lazy-storage/fits-word`).

**Attacks that found nothing:** kernel objects in the table of kept kernels past its size, operands that are the same tensor as the output, integers and
grids at and past 64 bits (the entry in C was never less safe than `Host.verdict`; `in-place/operands`, `integers/grids`), launches in place in one call
of C with the input held elsewhere and not (`in-place/lasting`), two buffers exchanged in place (`in-place/two-outputs`), kernels registered by modules, libraries of the cache
that were exchanged, overwritten or cut off, first launches from twelve tasks, 42 settings of the flags of clang and GCC.

**Documented by the libraries, and refuted here:**

* on the device (gap `device-fn`): `device/exp`, `log`, `sin`, `cos`, `sin-cos`, `tanh` and `device/powers/kernel-pow` (`x ^ n` for
  `n ≥ 4`) are the device's built-ins, the semantics says the host's;
* `device/div`, `device/sqrt`, `CLFloat32/div`, `CLFloat32/sqrt`, `CLComplex32/powers/negative` (gap `device-scalar`): the Iris Xe does
  not round divisions and square roots correctly, and says so;
* `storage/nan-bytes/*`, `storage/lazy-storage/fits-word`, `uninit/through-fits-word`: the beliefs about the bytes of a NaN and
  about storages in memory.

**Differences that need an assumption** (*differs*): with `NUMLEAN_OPENCL_SCALAR_FN=device`, an opt-in documented as unsound, the functions
of device scalars are not the host's (`CLFloat32/device-mode`), and the `sin` and `tanh` of a kernel are not the ones of the device's scalars
on the Iris Xe, though both are its built-ins (`device/fn-device-mode`, `device/lib-op/tanh`). The key of a library on the disk has the path, the
size and the time in seconds of the compiler, `PATH` and `LD_LIBRARY_PATH`: a compiler that reads its flags from a file of the home directory
(`jit/cache/home`; documented), or one replaced by a file of the same size within the same second (`jit/cache/same-time`), gets the libraries of the other.

**Changed with the kernel launch**: `config/wide/*` compare the build for the widest vectors of the CPU, on this one `avx2,fma`, so the build
for AVX-512 had no run; gone are `forged/compiled-*` (there is no
`Host.Compiled` to forge); `fuzz/*` launch by the JIT in place of code compiled with the package.

## Add a test

Put it in the module of its gap (or add a module and list it in `NumLeanNativeFalse.lean`), and name the gap it
attacks; a new gap goes into `NumLeanNativeFalse/Gaps.lean` with every declaration it involves. A kernel is an ordinary
definition; `launch X k params ins gdims init` compares its launches with the semantics:

```lean
def myK : ElemKernel .real := kernel% [x] => return x[gid] * 2

mk here% "name" .plumbing Gaps.printedC "One sentence: what runs, and against what." fun _ => do
  return launch p32 myK () (AnyBuf.ofTensor (marks p32 16), ()) [16] (vec 16 fun _ => 0)
```

Prefer a test that needs no assumption and is deterministic, so that what it finds can go to `Certified/`.
