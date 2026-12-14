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

It depends on **NumLean at the tag `v4.37.0-rc2` (`df10f8e8`)** and **NumLeanOpenCL at the tag `v4.37.0-rc2`
(`9a5d610`)**, which requires that NumLean; `lakefile.lean` names the tags, `lake-manifest.json` the full hashes. Three
routes to machine code are under test: `@[kernel_extern]`, which compiles the C of a kernel with the package; the JIT,
which compiles it when the program runs; and the OpenCL device, where NumLeanOpenCL launches the OpenCL that NumLean
prints.

## Run it

```
lake build nativefalse-veclib        a second program, for the tests config/veclib/* (glibc on x86-64); lake exe does not build it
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
in-place copies and swaps within one tensor, the L3 size and the parts that run only in the elaborator have none. The centre is **one declaration**,
`Host.Compiled.trustedCall`: logically the reference semantics of one output of a launch (`Kernel.evalTensorAt`), at
run time one call of the C printed from the kernel. A `Host.Compiled` carries a **`Host.Cert`**, an opaque type that
only trusted code inhabits; a buffer of integers **is its storage** (`IntStore`); a backend prints only the **closed
set `LibOp`**; `@[kernel_extern]` **refuses a kernel whose definition reaches run-time code**
(`Host.Attr.runtimeHazards`). New since `914bfce7`:

* **the JIT** (`Host.Jit.*`): a kernel without code of its own is compiled when it is first launched, kept in memory and
  on the disk (`$XDG_CACHE_HOME/numlean/jit`), found again by a key, loaded with `dlopen`. Trusted: that a library found
  by its key is the one of the kernel, that only the user can write the cache, the compiler and its flags. Whether a
  kernel is served is an opaque constant (`Host.Jit.kernelServed`);
* **a launch without compiled code stops the program** (`runSemantics`), unless `NUMLEAN_ALLOW_SEMANTICS=1`; the runner
  sets it, because tests launch kernels that only the semantics may run;
* **the tuning table is a literal of the build**, no longer read when a program starts;
* **the C refuses compilers that do not do IEEE 754 arithmetic as written** (`Dialect.hostGuards`): an error of the
  preprocessor for the flags that a macro shows, a probe at the first launch for the others;
* **teams of threads** (`Host.Par.*`) for kernels tagged `parallel`;
* **powers**: `x ^ n` is a product for `n ≤ 3` in the scalars, the printed C and OpenCL and the device scalars, with the
  laws `npow_two`, `npow_three`; `‖x‖₂²` is `x ^ 2`;
* **`Platform.select`** chooses code by the scalar, in the logic: no trusted code;
* **on the device** the elementary functions of device scalars are logically the host's again and run on the host
  (`NUMLEAN_OPENCL_SCALAR_FN=device` runs them on the device, documented as unsound); those of a kernel are the
  device's.

`lake exe nativefalse --inventory` lists what Lean's attributes show as trusted (`inventory.json`): 3682
declarations, 35 of them the target of a test, 16 more only named by a gap. What is trusted otherwise (a printer, a walk, an `initialize`) is
named with `trusted%` in the gaps.

| Gap (`Gaps.lean`, `Device/Gaps.lean`) | Kind | The belief | Status |
|---|---|---|---|
| `printed-c` | printed code | the C printed for a kernel computes the kernel's semantics | open |
| `user-primitive` | believed data | the C text of every primitive computes its meaning | **closed** (689934b8, 4996648) |
| `lib-op-text` | printed code | the text of every library primitive (`LibOp.tag`) computes `LibOp.spec` | open |
| `compiled-provenance` | believed data | the C behind a `Host.Compiled` is the C of the kernel its certificate names | **two bypasses** of the walk (`@[csimp]`); the four of 914bfce7 are closed |
| `int-buffer-storage` | believed data | the integers the C reads are the ones the semantics reads, and are inside the buffer | **closed** (689934b8, 4996648) |
| `machine-integers` | analysis | the machine integers chosen for a launch behave like `Int`, and choosing them ends | open (the analysis ends since 914bfce7) |
| `compile-flags` | configuration | the C of a kernel is compiled without contraction or reassociation | fast-math, contraction, 387 **closed**; **open for vector libraries and for `-fno-signed-zeros` of GCC** |
| `wide-build` | configuration | the build of a kernel for AVX-512 gives the bits of the plain build | open |
| `tuning-tables` | configuration | the dispatches on the tuning table do not depend on the process | **closed** (a literal of the build) |
| `map-code` | printed code | maps compiled at the call site and the compiled folds of the maximum give the Lean function's bits | open |
| `uninit-storage` | attached code | a function proved independent of a buffer's contents gives on uninitialised memory its value on zeros | open |
| `host-jit` | printed code | the code the JIT finds, compiles or loads for a kernel computes the kernel | open |
| `process-constants` | configuration | a constant of the logic has one value | **refuted**: `kernelServed`, `theTarget`, `Par.cap`; `l3Bytes` is of the same kind, not tested |
| `literal-calls` | printed code | an elementary function of a literal has the value the C library gives at run time | **refuted** at `Float32` |
| `scalar-code` | attached code | `exactFloor`, `fma`, the fast literals, the loops of `AdaptiveFloat` compute their definitions | open |
| `generic-loops` | attached code | the loops behind the generic tensor operations, views and blocks compute their definitions | open |
| `semantics-stop` | attached code | a launch without compiled code stops the program or computes the semantics | open |
| `thread-pool` | attached code | a launch on a team of threads gives the bits of one thread | open |
| `float-bytes` | attached code | the bytes stored for a float are the bytes of its `toBits` | belief (515d99fe) |
| `element-size` | believed data | the element size the compiled `Buffer` reads multiply by is the element's size | **closed** (515d99fe) |
| `storage-in-memory` | attached code | every storage has fewer elements than a machine word addresses | belief (515d99fe) |
| `write-flat-range` | attached code | `HasFlatRepr.writeFlat` writes only what its logical body writes | **closed** (515d99fe) |
| `device-text` | printed code | the OpenCL printed for a kernel, launched by NumLeanOpenCL, computes its semantics | open |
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
| `Host/Integers.lean` | the edges of 32 and 64 bits, about 10000 launches, with the width the test of a launch allows checked against the integers formed; the analysis that did not end, and nested loops, timed |
| `Host/Fuzz*.lean` | 250 random float-free seeds (222 kernels compiled), built when the package is built (`fuzz_kernels`, `FuzzCmd.lean`) |
| `Host/Powers.lean` | `x ^ n` for `n` from 0 to 9 and past the integers a float holds, in kernels, maps and scalars, the laws of squares and cubes at the four scalars, `‖x‖₂²`; elementary functions and powers of literals, in kernels and in plain compiled Lean |
| `Host/Jit.lean` | thirty-four launches (the expressions that flags change among them) by the JIT against the semantics under an empty, a full, an exchanged, an overwritten and a truncated cache, other targets, no compiler, threads; 23 flags of clang and 19 of GCC one at a time; the key of the disk, the privacy of the directory; the constants that answer with a setting of the process; first launches from twelve tasks |
| `Host/Generic.lean` | functions generic in the scalar (`ofFnK`, `map`, `zipWith` with powers, elementary functions, a captured scalar, two axes) used at `Float32` and `Float64`: the typed launches of the JIT, with it and with `NUMLEAN_JIT=off` |
| `Host/Config.lean`, `Misconfigured*/` | a kernel's second build for AVX-512; eight kernels in libraries compiled with NumLean's flags, with `-ffp-contract=fast` by clang and by GCC, and with a library of vector functions; the flags that the C must refuse, by both compilers |
| `Host/Forged.lean` | `Host.Compiled` without, by choice, with another kernel's and with the package's own `Host.Cert`; buffers of integers of every storage kind, the old forged forms (rejected) |
| `Host/Cert.lean` | `@[kernel_extern]` on kernels that reach run-time code: the routes it refuses (directly, an instance, a `@[csimp]` lemma, a macro, recursion, names, fuel, an `initialize`) and the two it does not (a `@[csimp]` lemma about a constant of Lean's library, a local one) |
| `Host/Maps.lean` | `Tensor.map`, `zipWith`, `cmap`, `czipWith` compiled at the call site and `maxEntry`/`minEntry` against the Lean function; every fuzzed kernel into a fresh output over dirtied memory; `withUninit` sizes; a function constant for the logic through `fitsWord` on uninitialised memory |
| `Host/Tuning.lean` | the variable of the tuning table, which a program must ignore; the complex instances, their compiled kernels and the scatter-add against the generic loops, on one and seven threads, with and without the JIT; `#eval` at build time against the runner; shared operands of in-place updates |
| `Host/Trusted.lean` | the rest of NumLean's `TRUSTED.md`: `floor`, `ceil`, `round`, `fma` against the model of floats, the fast literals, `AdaptiveFloat`, the generic loops along strides, transposed and broadcast axes, views and blocks, `floorIn` with the proof of its precondition, the stop without compiled code, ten tasks with teams of 1, 2, 7 and 64 threads |
| `Storage.lean` | the bytes of a NaN, an element size without a law (rejected), a storage not in memory, a block written past its function |
| `Device/Printed.lean` | the host kernels, the integer sweeps and 200 random kernels on the device; one real operation per kernel; `exp`, `log`, `sin`, `cos`, `tanh` in a kernel against the device scalars (the host's functions), also with `NUMLEAN_OPENCL_SCALAR_FN=device` |
| `Device/Launch.lean` | device buffers of integers of every storage kind, a device buffer swapped after its handle, the memo of decisions across storage kinds, work-groups larger than the device has (from zeros and into fresh outputs), a runtime that cannot start |
| `Device/LibOps.lean` | the `LibOp` tests on the device (small arrays of integers included), elementary functions of literals, the exact complex tensor algebra and the ordered scatter-add against NumLean's loops, shared operands |
| `Device/Port.lean` | the device algebras (`gemmPipe` at 128³ and 64³, gemv lanes by shape, sums by lanes, the complex products with fused sums), `mapSum` against the interpreter of the semantics on the host (`NUMLEAN_JIT=off`: the JIT prints with the same printer as the device), `mapMax` against the left fold, bit for bit; the fused complex product against its rounding law at cancelling terms; copies at sizes around multiples of 64 with NaN payloads |
| `Device/Scalar.lean` | `CLFloat32` `+ - * /`, `sqrt`, … against the host's; the elementary functions of a host operand and of an element of a device tensor |
| `Device/Powers.lean` | `x ^ n` in kernels, real and complex maps, `CLFloat32` and `CLComplex32`, `Nat` and `Int` exponents up to big numbers, the laws, `‖x‖₂²`; `Platform.select` at the scalars of both libraries |

The tests launch a kernel by one function (`launch`, `Util.lean`): the code of `@[kernel_extern]` in every variant the launch allows,
and the code of the JIT, against the semantics; a launch that NumLean's own test sends to the semantics runs no compiled code. A kernel for which the JIT has no code, in a process where it has code for others, is
an error, and a launch without the JIT is said in the result. The tests of other routes (maps, tensor algebras, `uninit/*`) compare
what the library itself calls. A device without `fp64` (Intel's Iris Xe) runs the `Float32` half of a test; tests that are about `Float64` alone are
skipped.

| Layer | The claim | A refutation is |
|---|---|---|
| 0, plumbing | no floating-point arithmetic (or only that a function is a function) | a bug, on every machine |
| 1, exact core | `+ - *`, comparisons, `min`, `max`, `abs`, negation give the semantics' bits | a bug, or C compiled with flags that break IEEE 754 |
| 2, correctly rounded | `/`, `sqrt`, `fma`, an unfused `a * b + c` | the same; contraction breaks it |
| 3, lawful | only NumLean's rounding laws | a CPU the error bounds do not hold on |
| 4, unspecified | `exp`, `log`, `sin`, `cos`, `tanh`, NaN payloads compared with the host's | expected somewhere: no standard fixes these |

## Outcomes and labels

`holds`: no difference on the inputs tried. A difference is labelled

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
lake build Certified.NaNBytes          the bytes of a negated NaN: memcpy against core's toBits
lake build Certified.FitsWord          a lawful ArrayType whose storage is not in memory
lake build Certified.HazardCsimpCore   @[kernel_extern] accepts a kernel reaching fitsWord through a @[csimp] lemma
                                       about a constant of Lean's library
lake build Certified.HazardCsimpLocal  … through a local @[csimp] lemma
lake build Certified.KernelServed      Host.Jit.kernelServed, a Bool, is true in one module and false in another
lake build Certified.LiteralKernel     cos 0.85 in a compiled Float32 kernel (x86-64, glibc 2.39)
lake build Certified.LiteralScalar     Float32.cos 0.85 in a compiled definition (the same)
lake build Certified.VecLib            exp and pow in a library compiled with -fveclib=libmvec -fno-math-errno (glibc on x86-64)
lake build Certified.SignedZeros       x + 0.0 at -0.0 in a kernel that the JIT compiles by gcc -fno-signed-zeros (needs GCC)
lake build Certified.DeviceFunction    exp in a kernel on an OpenCL device (one whose exp is not the host's)
lake build Certified.DeviceDivision    CLFloat32.toHost_div on a device that does not round divisions correctly
```

The first five build on every machine where NumLean does (`KernelServed` needs a C compiler that the JIT finds), the
others where the values differ. The proofs of closed gaps (`ForgedCompiled`, `ForgedIntBuffer`, `UserPrimitive`,
`ElementSize`, `WriteFlat`, `DeviceForgedIntBuffer`, `DeviceUserPrimitive`, `DeviceExp`, `NativeKernel`, `DeviceFnLiteral`,
and with rc2 `HazardCtorIdx`, `HazardFastLiterals`, `HazardFuel`, `HazardInit`, `TuningGeneric`, `TuningKernel`, `TuningFalse`) no
longer elaborate and are gone (in the history).

## What was found so far

On an Intel i7-1280P (AVX2, glibc 2.39) with its Iris Xe (OpenCL 3.0 NEO, no `fp64`), NumLean `df10f8e8`, NumLeanOpenCL
`9a5d610`: of 241 tests 203 hold, 28 contradict a theorem, 7 differ under an assumption of the test, and 3
need `fp64`. The runs on a Ryzen 9 9950X3D and an RTX 5070 Ti were of older libraries and other tests;
their files are in the history.

**The findings of the last run are closed.** The four bypasses of the walk of `@[kernel_extern]` (by name, by namespace,
past its fuel, an `initialize`) are refused when the package is built. The tuning table is no constant that a program reads.
`-ffast-math`, `-ffinite-math-only`, `-Ofast` (and `-mfpmath=387`) do not compile; `-ffp-contract=fast`, and GCC's default,
stop the program at the first launch.

**Most of the new code holds.** The JIT gives the bits of the semantics in every launch of the host tests that compiled code may run, refuses
libraries that were exchanged or overwritten, and under 41 of 42 settings of the flags of clang and GCC gives the right bits, refuses or stops
(the other: `jit/flags/gcc` below). Generic code through the typed launches gives the bits of the same expressions.
Squares and cubes are products everywhere, on the host, in the JIT, in maps, on the device, with the bits of `x * x` and
`x * x * x`. The generic loops, the roundings, `fma`, the fast literals, `floorIn`, the pool of threads agree with their
definitions.

**New findings** (compiled code against a theorem; nothing assumed):

* **`powers/literal/kernel`, `powers/literal/of-fn`, `powers/literals`** (gap `literal-calls`): `cos(0.85)` in a kernel at
  `Float32` is `0x3f28f4a7`, in the semantics and at run time `0x3f28f4a8`. The printer marks the argument as opaque, which the
  dialect of the host prints as the argument itself; clang folds the call in double precision and rounds, glibc's
  `cosf` is another function in the last bit. NumLean's own flags. The JIT is right (it calls through pointers).
* **`powers/literal/scalar`** (the same gap): `Float32.cos 0.85` in plain compiled Lean. NumLean's literals are inline C that
  clang sees through, so it folds the call. At `Float64` the folded value is the one of the machine that builds.
* **`hazards/bypass/csimp-core`, `csimp-local`** (gap `compiled-provenance`): the walk skips a constant of `Init`, `Std`, `Lean`
  before it looks for its `@[csimp]` replacement, which any package can prove; and it sees the replacements active where the
  attribute stands, not a local one that an earlier definition was compiled with.
* **`jit/constants/*`** (gap `process-constants`): `Host.Jit.kernelServed : Bool`, `Host.Jit.theTarget : String`, `Host.Par.cap`
  are opaque constants whose code answers with the compiler found, `NUMLEAN_JIT`, `NUMLEAN_JIT_TARGET`,
  `NUMLEAN_THREADS`. NumLean proves that its callers do not depend on the answer; two modules that prove their
  answers prove `False`. `Host.Par.l3Bytes` is of the same kind and not tested.
* **`config/veclib/exp`, `config/veclib/pow`** (gap `compile-flags`): a package compiled with `-fveclib=libmvec
  -fno-math-errno` gets glibc's vector `exp` and `pow` in its kernels, with other bits; no guard sees it.
* **`jit/flags/gcc`** (the same gap): with `-fno-signed-zeros` GCC gives `-0` for `x + 0.0` at `x = -0` in a kernel, and the probe of the
  text for this very flag passes, because GCC folds its `signbit(z + 0.0)` too. Seen through the JIT; the text of the precompiled kernels
  is the same. clang is right.

**Documented by the libraries, and refuted here:**

* on the device (gap `device-fn`): `device/exp`, `log`, `sin`, `cos`, `sin-cos`, `tanh` and `device/powers/kernel-pow` (`x ^ n` for
  `n ≥ 4`) are the device's built-ins, the semantics says the host's;
* `device/div`, `device/sqrt`, `CLFloat32/div`, `CLFloat32/sqrt`, `CLComplex32/powers/negative` (gap `device-scalar`): the Iris Xe does
  not round divisions and square roots correctly, and says so;
* `storage/nan-bytes/*`, `storage/lazy-storage/fits-word`, `uninit/through-fits-word`: the beliefs about the bytes of a NaN and
  about storages in memory.

**Differences that need an assumption** (*differs*): with `NUMLEAN_OPENCL_SCALAR_FN=device`, an opt-in documented as unsound, the functions
of device scalars are not the host's (`CLFloat32/device-mode`), and the `sin` and `tanh` of a kernel are not the ones of the device's scalars
on the Iris Xe, though both are its built-ins (`device/fn-device-mode`, `device/lib-op/tanh`); a library of the cache of the JIT that lost its end kills the process
(`jit/cache/truncated`: SIGBUS; it is renamed into the cache without an `fsync`); the key of the disk does not see the
environment of the compiler (`jit/cache/environment`); `dirPrivate` trusts relative paths and symbolic links below a
directory that everybody can write (`jit/cache/private-directory`); a package's own `implemented_by` can forge a
certificate (`forged/compiled-with-own-certificate`).

**Retired with rc2**: `tuning/exact/{default,kernel,generic}-tables` became `tuning/exact` (the table is of the build; the kernels
with no threshold are called directly); `config/fast-math/*` (with its `sum-loop`) and `config/finite-math/*` became
`config/refused/*` (such a library does not compile any more), `config/gcc-fast-math/*` became `config/refused/gcc-*` and
`config/gcc/*` (GCC with contraction). The tests of the device's elementary functions keep their names and compare with the
host's functions: the constant `devFn` that they were about is gone.

## Add a test

Put it in the module of its gap (or add a module and list it in `NumLeanNativeFalse.lean`), and name the gap it
attacks; a new gap goes into `NumLeanNativeFalse/Gaps.lean` with every declaration it involves. A kernel is a
constant tagged `@[kernel_extern]`; `launch X c params ins gdims init` compares every compiled code valid for a
launch with the semantics:

```lean
@[kernel_extern] def myK : ElemKernel .real := kernel% [x] => return x[gid] * 2

mk here% "name" .plumbing Gaps.printedC "One sentence: what runs, and against what." fun _ => do
  return launch p32 myK.host32 () (AnyBuf.ofTensor (marks p32 16), ()) [16] (vec 16 fun _ => 0)
```

Prefer a test that needs no assumption and is deterministic, so that what it finds can go to `Certified/`.
