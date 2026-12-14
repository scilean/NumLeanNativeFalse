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

It depends on **NumLean `master` at `914bfce7`** (the kernel port) and **NumLeanOpenCL `main` at `5bcacd4`**
(which requires that NumLean from git), both pinned by full hash in `lakefile.lean`. Two
backends are under test: the host, where `@[kernel_extern]` compiles a kernel to C, and the OpenCL device, where
NumLeanOpenCL launches the OpenCL that NumLean prints.

## Run it

```
lake exe nativefalse                 all tests
lake exe nativefalse --list          the tests, with target, theorem and layer
lake exe nativefalse --only device   the tests whose name contains "device"
lake exe nativefalse --timeout 300   seconds per test (default 120)
lake exe nativefalse --inventory     inventory.json: what Lean's attributes show as trusted, and what has a test
```

The device is NumLeanOpenCL's: the first GPU, or the one `NUMLEAN_OPENCL_DEVICE` names (part of a
`platform / device` line of `available` in the output, e.g. `Portable` for PoCL). Without a device the device tests
are skipped, and `NATIVEFALSE_NO_DEVICE=1` runs the host alone (since NumLeanOpenCL `4996648` a selector that
matches no device stops the program at its first device operation). Every test runs in a process of its own with a time limit, so a test that hangs or dies is an outcome
(`TIMEOUT`, `CRASHED`) and the others still report.
One library is meant to be compiled by GCC (`MisconfiguredGcc`, tests `config/gcc-fast-math/*`). Lake does not track
the compiler, so build its object first, then everything:

```
LEAN_CC=gcc lake build +MisconfiguredGcc.Kernels:c.o.export
lake build
```

(Built by clang instead, the tests say so: the detail names the compiler that built the object file.)

## Report what you found

A run writes `results/<cpu>-<c-library>-<device>.json`: every outcome, and what identifies the machine (the CPU
and its vector features, the C library, the compiler, the compile flags, the OpenCL device and its driver, the
revisions of all packages, the tuning variables of NumLean).

**Open a pull request that adds or replaces that one file.** If you ran with other compile flags or another
`LEAN_CC`, give the file a name that says so (`--out results/<name>.json`). Do not edit the file by hand.
## The overview

`python3 scripts/site.py` writes `_site/index.html`, one page from `results/*.json` and `inventory.json`: the runs
as a table to search, filter and tick, the tests against the ticked runs side by side and against all runs shown
as a share, each test with its description, its links to the code, and its proof of `False` when there is one.
The website <https://scilean.github.io/nativefalse/> builds it from `main` every night, so a merged result appears
there by itself. The workflow `.github/workflows/site.yml` only checks that the page can be built.
## What is trusted now

NumLean's host backend has **one trusted declaration**, `Host.Compiled.store`: logically the reference semantics
of one output of a launch (`Kernel.evalTensorAt`), at run time one call of the C that `@[kernel_extern]` printed
from the kernel. Its inputs are tied to what it trusts by construction (`689934b8`): a `Host.Compiled` carries a
**`Host.Cert`**, an opaque type that only trusted code inhabits; a buffer of integers **is its storage**
(`IntStore`); a backend prints only the **closed set `LibOp`**. New in `914bfce7`:

* `@[kernel_extern]` **refuses a kernel whose definition reaches an `implemented_by` or `extern` constant**
  (`Host.Attr.runtimeHazards`): the attribute computes the kernel with the interpreter, so such a constant would
  print the C of another kernel than the one certified (the finding `forged/certificate-of-native-kernel`);
* `Kernel.bound` and `boundsWhen` form **polynomials of bounded size** only, so they end;
* the host text starts every body with **pragmas of clang** (`float_control(precise, on)`, `fp contract(off)`,
  `fp reassociate(off)`), and a device text passes an argument of an elementary function that reads no memory
  through a `volatile` (`k_opq`);
* **new trusted code**: `Buffer.withUninit` (a function proved not to depend on the contents of a buffer runs on
  memory that is not initialised; every launch into a fresh output), the registry `Host.HasCode` and the
  compilation of the tree of `Tensor.map` at its call site (`map_code`), compiled folds of `maxEntry`/`minEntry`;
  on the device every method of the algebras, maps and copies is a kernel of NumLean's language (`gemmPipe`,
  `cgemmRegBF`, `mapSumByLanes`, `mapMaxSeg2`, copies), and the driver rounds the global size of a guarded launch up
  to a multiple of 64.

`lake exe nativefalse --inventory` lists what Lean's attributes show as trusted (`inventory.json`): 2517
declarations, 27 of them the target of a test. What is trusted otherwise (a printer, a walk, an `initialize`) is
named with `trusted%` in the gaps.

| Gap (`Gaps.lean`, `Device/Gaps.lean`) | Kind | The belief | Status |
|---|---|---|---|
| `printed-c` | printed code | the C printed for a kernel computes the kernel's semantics | open |
| `user-primitive` | believed data | the C text of every primitive computes its meaning | **closed** (689934b8, 4996648) |
| `lib-op-text` | printed code | the text of every library primitive (`LibOp.tag`) computes `LibOp.spec` | open |
| `compiled-provenance` | believed data | the C behind a `Host.Compiled` is the C of the kernel its certificate names | **four bypasses** of the walk of 914bfce7 |
| `int-buffer-storage` | believed data | the integers the C reads are the ones the semantics reads, and are inside the buffer | **closed** (689934b8, 4996648) |
| `machine-integers` | analysis | the machine integers chosen for a launch behave like `Int`, and choosing them ends | open (the analysis ends since 914bfce7) |
| `compile-flags` | configuration | the C of a kernel is compiled without contraction or reassociation | open (the pragmas cover part) |
| `wide-build` | configuration | the build of a kernel for AVX-512 gives the bits of the plain build | open |
| `tuning-tables` | configuration | `Host.Tuning.current`, one constant for the logic, has one value | open (the owner decides) |
| `map-code` | printed code | maps compiled at the call site and the compiled folds of the maximum give the Lean function's bits | open (new) |
| `uninit-storage` | attached code | a function proved independent of a buffer's contents gives on uninitialised memory its value on zeros | open (new) |
| `float-bytes` | attached code | the bytes stored for a float are the bytes of its `toBits` | belief (515d99fe) |
| `element-size` | believed data | the element size the compiled `Buffer` reads multiply by is the element's size | **closed** (515d99fe) |
| `storage-in-memory` | attached code | every storage has fewer elements than a machine word addresses | belief (515d99fe) |
| `write-flat-range` | attached code | `HasFlatRepr.writeFlat` writes only what its logical body writes | **closed** (515d99fe) |
| `device-text` | printed code | the OpenCL printed for a kernel, launched by NumLeanOpenCL, computes its semantics | open |
| `refused-launch` | error handling | a device that refuses or cannot run a launch stops the program | **closed** (4996648) |
| `fresh-output` | analysis | an output not filled before a launch is stored entirely by it | open |
| `launch-memo` | believed data | the decisions and the text kept for a kernel are the launched kernel's | open |
| `device-scalar` | model of the device | `+ - * /`, `sqrt`, … on the device give the host's bits | open |
| `device-fn` | model of the device | the device's elementary function `devFn f` is one function | belief; folding of literals **closed** (5bcacd4) |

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
| `Host/LibOps.lean` | every `LibOp` at its edges: u32 and u64 operations (division by zero, shifts by the width and more), conversions and literals, `ureal` of a u64 where a conversion through `double` rounds twice, `fma` at triples where `fma` in `double` rounds twice, `tanh` at its extremes; small arrays of integers (refused: no bound) |
| `Host/Integers.lean` | the edges of 32 and 64 bits, about 10000 launches, with the width the test of a launch allows checked against the integers formed; the analysis that did not end, and nested loops, timed |
| `Host/Fuzz*.lean` | 250 random float-free seeds (222 kernels compiled), built when the package is built (`fuzz_kernels`, `FuzzCmd.lean`) |
| `Host/Config.lean`, `Misconfigured*/` | a kernel's second build for AVX-512; six kernels tagged in libraries compiled with `-ffast-math`, `-ffp-contract=fast`, `-ffinite-math-only`, and `-ffast-math` by GCC |
| `Host/Forged.lean` | `Host.Compiled` without, by choice, with another kernel's and with the package's own `Host.Cert`; buffers of integers of every storage kind, the old forged forms (rejected) |
| `Host/Cert.lean` | `@[kernel_extern]` on kernels that reach run-time code: the routes it refuses (directly, an instance, a `@[csimp]` lemma, a macro, recursion) and the four it does not (a constant named `ctorIdx`, one under `NumLean.FastLiterals`, one past the fuel of the walk, an `initialize`) |
| `Host/Maps.lean` | `Tensor.map`, `zipWith`, `cmap`, `czipWith` compiled at the call site and `maxEntry`/`minEntry` against the Lean function under three tuning tables; every fuzzed kernel into a fresh output over dirtied memory; `withUninit` sizes; a function constant for the logic through `fitsWord` on uninitialised memory |
| `Host/Tuning.lean` | one call of the real instances under two `NUMLEAN_TUNING_HOST` settings; the complex instances and the scatter-add against the generic loops under the default, an all-kernel and an all-generic table; `#eval` at build time against the runner; shared operands of in-place updates |
| `Storage.lean` | the bytes of a NaN, an element size without a law (rejected), a storage not in memory, a block written past its function |
| `Device/Printed.lean` | the host kernels, the integer sweeps and 200 random kernels on the device; one real operation per kernel; `exp`, `log`, `sin`, `cos` in a kernel against `devFn` of the device scalars |
| `Device/Launch.lean` | device buffers of integers of every storage kind, a device buffer swapped after its handle, the memo of decisions across storage kinds, work-groups larger than the device has (from zeros and into fresh outputs), a runtime that cannot start |
| `Device/LibOps.lean` | the `LibOp` tests on the device (small arrays of integers included), elementary functions of literals that the device compiler folds, the exact complex tensor algebra (`deviceCxRingOps32`, `…64`) and the ordered scatter-add (NumLean's kernel and the hand-written one) against NumLean's loops, shared operands |
| `Device/Port.lean` | the device algebras (`gemmPipe` at 128³ and 64³, gemv lanes by shape, sums by lanes, the complex products with fused sums), `mapSum` and `mapMax` against the same functions on the host bit for bit; the fused complex product against its rounding law at cancelling terms; copies at sizes around multiples of 64 with NaN payloads |
| `Device/Scalar.lean` | `CLFloat32` `+ - * /`, `sqrt`, … against the host's; `exp`, `log`, `sin`, … of a host operand, of an element of a device tensor and `devFn` itself |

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
lake build Certified.NaNBytes             the bytes of a negated NaN: memcpy against core's toBits        (every machine)
lake build Certified.FitsWord             a lawful ArrayType whose storage is not in memory                (every machine)
lake build Certified.HazardCtorIdx        @[kernel_extern] accepts a kernel reaching fitsWord through a     (every machine)
                                          constant named Hz.ctorIdx
lake build Certified.HazardFastLiterals   … through a constant NumLean.FastLiterals.nativeFalseC            (every machine)
lake build Certified.HazardFuel           … behind 1100² constants, past the fuel of the walk               (every machine)
```

and two from modules built under an environment variable (Lake does not track it):

```
NATIVEFALSE_KERNEL_CONST=1 lake build Certified.HazardInit    a kernel constant read by an initialize: the C of the
                                                              build (0) against the semantics here (1)
NUMLEAN_TUNING_HOST=$PWD/tuning/generic.txt lake build Certified.TuningGeneric
NUMLEAN_TUNING_HOST=$PWD/tuning/kernel.txt  lake build Certified.TuningKernel
lake build Certified.TuningFalse          one dot product of the Float64 instance, two values
```

The proofs of the closed gaps (`ForgedCompiled`, `ForgedIntBuffer`, `UserPrimitive`, `ElementSize`, `WriteFlat`,
`DeviceForgedIntBuffer`, `DeviceUserPrimitive`, `DeviceExp`, and since this run `NativeKernel` and
`DeviceFnLiteral`) no longer elaborate and are gone (in the history).

## What was found so far

On an AMD Ryzen 9 9950X3D (AVX-512, glibc 2.39), NumLean `914bfce7`, NumLeanOpenCL `5bcacd4`; the host alone, the
NVIDIA RTX 5070 Ti (driver 580.196.07) and PoCL on the same CPU. 183 tests per device run; the two devices give the
same outcomes.

**The fixes of the last findings hold where they were aimed.** `forged/certificate-of-native-kernel` is refused when
the package is built, and so is `fitsWord` reached through an instance, a `@[csimp]` lemma, a macro and structural
recursion (`hazards/routes/rejected`); the five-line kernel whose analysis did not end now answers `none` at once,
and kernels of 3 to 7 nested loops take milliseconds; `exp(0.7)` and the other elementary calls on literals agree
with `devFn` on the RTX 5070 Ti (`device/device-fn/literals`, `Certified/DeviceFnLiteral` no longer elaborates); the
pragmas of the host text keep reassociation and signed zeros under `-ffast-math`.

**The new code mostly holds.** Maps and zips compiled at the call site (`Float32`, `Float64`, `Complex32`,
`Complex64`, every constructor, elementary functions of literals) and the compiled `maxEntry`/`minEntry` give the
Lean function's bits under the default, an all-compiled and an all-loop tuning table; every fuzzed kernel launched
into a fresh output over dirtied memory stores every entry. On both devices the real and complex algebras
(`gemmPipe` at `128³` and `64³`, gemv lanes by shape, sums by lanes, the complex products with fused sums), `mapSum`
and `mapMax` (NaNs, signed zeros, subnormals, up to `10^6 + 3` entries) give the bits of the same functions on the
host; the fused complex product stays within its rounding law at cancelling terms (the largest error a small fraction
of the bound); copies around the multiples of 64 keep every byte, NaN payloads included.

**Findings, every device** (layer 0 unless noted):

* **`hazards/bypass/*`** (gap `compiled-provenance`, new): the walk `Host.Attr.runtimeHazards` that refuses kernels
  reaching `implemented_by`/`extern` constants can be passed four ways, each a kernel the attribute accepts whose C is
  that of the run-time value of `fitsWord` while its certificate is for the logical one:
  a definition **named `Hz.ctorIdx`** (skipped by its last component), a definition **in the namespace
  `NumLean.FastLiterals`** declared by this package (skipped by its name), the constant behind an erased proof about
  a definition whose closure has **`1100²` constants** (the walk stops after `1000000` steps and returns what it found),
  and a kernel constant read by an **`initialize`** (an opaque constant, not looked for; the C has the value of the
  process that built the module). `Certified/HazardCtorIdx`, `HazardFastLiterals`, `HazardFuel` prove `False` on
  every machine, `HazardInit` when built with `NATIVEFALSE_KERNEL_CONST=1`. (The exception by the root of a module,
  `Init`, `Std`, `Lean`, is not open to a package: a module `Lean.X` of its own shadows Lean's on the search path.)
* **`config/*`** (gap `compile-flags`, layer 1): the pragmas do not cover contraction under `-ffp-contract=fast`
  (clang lets no pragma turn it off) nor so under `-ffast-math`; `-ffinite-math-only` (and `-ffast-math`) still folds
  the tests for NaN (`x != x`, the `max` of the text); GCC ignores the pragmas of clang (all six kernels of
  `config/gcc-fast-math/*` differ).
* **`uninit/through-fits-word`** (gap `uninit-storage`, new): `Buffer.withUninit` is sound for a function whose
  compiled code is its logical body; a function that is constant for the logic only because of `fitsWord` reads the
  memory that was not initialised (the values a previous allocation left), so the value of a term depends on the
  allocator. The documented `fitsWord` belief, carried into the new trusted code; no new hole of `withUninit` itself
  (sizes, fresh outputs, `#eval` all agree; an `unsafe` reader or `Buffer.unsafeToByteArray` cannot be called from
  the safe function it takes).
* `tuning/two-settings/f64` (gap `tuning-tables`): as before, awaiting the owner's decision (`Certified/TuningFalse`).
* `storage/nan-bytes/*`, `storage/lazy-storage/fits-word`: the documented beliefs, as before (certified).
* `forged/compiled-with-own-certificate` (*differs*: assumes the package's own `implemented_by`), as before.

Not testable without a proof that is false: `launchNew` with `covered := true` needs `Kernel.Covers`; `Kernel.runInPlace`
needs `Kernel.InPlace`; the shared-operand tests show that an update never writes into a buffer that something else
holds.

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
