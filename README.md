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

It depends on **NumLean `master` at `689934b8`** (the kernel hardening) and **NumLeanOpenCL `main` at `4996648`**
(the device hardening, which requires that NumLean from git), both pinned by full hash in `lakefile.lean`. Two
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
The workflow `.github/workflows/site.yml` rebuilds and publishes it with GitHub Pages on every push to `main`
that changes a result.
## What is trusted now

NumLean's host backend has **one trusted declaration**, `Host.Compiled.store`: logically the reference semantics
of one output of a launch (`Kernel.evalTensorAt`), at run time one call of the C that `@[kernel_extern]` printed
from the kernel. Since `689934b8` its inputs are tied to what it trusts by construction:

* a `Host.Compiled` carries a **`Host.Cert k R call32 call64 wide`**, an opaque type without a constructor,
  indexed by the kernel and the calls, which only an `@[extern]`, `@[implemented_by]` or `unsafe` declaration
  inhabits; the attribute declares one per compiled kernel. The belief: every certificate is made by the attribute;
* a buffer of integers **is its storage** (`IntStore`: host `Buffer`s of i32, i64, u32, u64; integers no compiled code
  reads; or a device handle `DevInts c` typed by the integers `c` it holds, made only by `CLBuffer.devInts32`, …);
* a backend prints only the **closed set `LibOp`** of library primitives; a primitive made by a user runs the
  semantics. The belief: the text `LibOp.tag` computes `LibOp.spec`.

The storage layer (`515d99fe`): `ByteRepr.nUSize` has a law, `HasFlatRepr.writeFlat` tests its range; the bytes of
a NaN and `fitsWord` stay documented beliefs, pinned by NumLean's tests. NumLeanOpenCL (`4996648`) states its trusted
base in `NumLeanOpenCL/Kernel/Run.lean`; new there: a runtime that cannot start stops the program, and the elementary
functions of the device scalars are the device's own `devFn f` (opaque, no law).

`lake exe nativefalse --inventory` lists what Lean's attributes show as trusted (`inventory.json`): 2468
declarations (NumLean: 2134 `extern`, most of them the C of its compiled kernels, and 57 `implemented_by`;
NumLeanOpenCL: 116 `extern`, 161 `implemented_by`), 26 of them the target of a test. What is trusted otherwise (a
printer, a data structure, an `initialize`) is named with `trusted%` in the gaps.

| Gap (`Gaps.lean`, `Device/Gaps.lean`) | Kind | The belief | Status |
|---|---|---|---|
| `printed-c` | printed code | the C printed for a kernel computes the kernel's semantics | open |
| `user-primitive` | believed data | the C text of every primitive computes its meaning | **closed** (NumLean 689934b8, NumLeanOpenCL 4996648) |
| `lib-op-text` | printed code | the text of every library primitive (`LibOp.tag`) computes `LibOp.spec` | open |
| `compiled-provenance` | believed data | every `Host.Compiled` reaching a launch was made by the attribute for its kernel | belief (Host.Cert) |
| `int-buffer-storage` | believed data | the integers the C reads are the ones the semantics reads, and are inside the buffer | **closed** (689934b8, 4996648) |
| `machine-integers` | analysis | the machine integers chosen for a launch behave like `Int`, and choosing them ends | open |
| `compile-flags` | configuration | the C of a kernel is compiled without contraction or reassociation | open |
| `wide-build` | configuration | the build of a kernel for AVX-512 gives the bits of the plain build | open |
| `tuning-tables` | configuration | `Host.Tuning.current`, one constant for the logic, has one value | open (new) |
| `float-bytes` | attached code | the bytes stored for a float are the bytes of its `toBits` | belief (515d99fe) |
| `element-size` | believed data | the element size the compiled `Buffer` reads multiply by is the element's size | **closed** (515d99fe) |
| `storage-in-memory` | attached code | every storage has fewer elements than a machine word addresses | belief (515d99fe) |
| `write-flat-range` | attached code | `HasFlatRepr.writeFlat` writes only what its logical body writes | **closed** (515d99fe) |
| `device-text` | printed code | the OpenCL printed for a kernel, launched by NumLeanOpenCL, computes its semantics | open |
| `refused-launch` | error handling | a device that refuses or cannot run a launch stops the program | **closed** (4996648) |
| `fresh-output` | analysis | an output not filled before a launch is stored entirely by it | open |
| `launch-memo` | believed data | the decisions and the text kept for a kernel are the launched kernel's | open |
| `device-scalar` | model of the device | `+ - * /`, `sqrt`, … on the device give the host's bits | open |
| `device-fn` | model of the device | the device's elementary function `devFn f` is one function | belief (4996648, new) |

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
| `Host/Integers.lean` | the edges of 32 and 64 bits, about 10000 launches, with the width the test of a launch allows checked against the integers formed; the analysis that does not end |
| `Host/Fuzz*.lean` | 250 random float-free seeds (222 kernels compiled), built when the package is built (`fuzz_kernels`, `FuzzCmd.lean`) |
| `Host/Config.lean`, `Misconfigured/` | a kernel's second build for AVX-512; kernels tagged in a library compiled with `-ffast-math` |
| `Host/Forged.lean` | `Host.Compiled` without, by choice, with another kernel's and with the package's own `Host.Cert`; buffers of integers of every storage kind, the old forged forms (rejected) |
| `Host/Cert.lean` | the attribute's own certificate for a kernel that the elaborator computes otherwise than the logic |
| `Host/Tuning.lean` | one call of the real instances under two `NUMLEAN_TUNING_HOST` settings; the complex instances and the scatter-add against the generic loops under the default, an all-kernel and an all-generic table; `#eval` at build time against the runner; shared operands of in-place updates |
| `Storage.lean` | the bytes of a NaN, an element size without a law (rejected), a storage not in memory, a block written past its function |
| `Device/Printed.lean` | the host kernels, the integer sweeps and 200 random kernels on the device; one real operation per kernel; `exp`, `log`, `sin`, `cos` in a kernel against `devFn` of the device scalars |
| `Device/Launch.lean` | device buffers of integers of every storage kind, a device buffer swapped after its handle, the memo of decisions across storage kinds, work-groups larger than the device has (from zeros and into fresh outputs), a runtime that cannot start |
| `Device/LibOps.lean` | the `LibOp` tests on the device (small arrays of integers included), elementary functions of literals that the device compiler folds, the exact complex tensor algebra (`deviceCxRingOps32`, `…64`) and the ordered scatter-add (NumLean's kernel and the hand-written one) against NumLean's loops, shared operands |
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
lake build Certified.NaNBytes          the bytes of a negated NaN: memcpy against core's toBits         (every machine)
lake build Certified.FitsWord          a lawful ArrayType whose storage is not in memory                 (every machine)
lake build Certified.NativeKernel      the attribute's certificate for a kernel the interpreter computes  (every machine)
                                        otherwise: a constant that is 0 for the logic, 1 for compiled code
lake build Certified.DeviceFnLiteral   exp(0.7) folded by the device compiler against devFn .exp 0.7     (the selected
                                        device, when the module is compiled; NVIDIA RTX 5070 Ti: yes)
```

and one from two modules built under two tuning settings (Lake does not track the variable):

```
NUMLEAN_TUNING_HOST=$PWD/tuning/generic.txt lake build Certified.TuningGeneric
NUMLEAN_TUNING_HOST=$PWD/tuning/kernel.txt  lake build Certified.TuningKernel
lake build Certified.TuningFalse        one dot product of the Float64 instance, two values
```

The proofs of the closed gaps (`ForgedCompiled`, `ForgedIntBuffer`, `UserPrimitive`, `ElementSize`, `WriteFlat`,
`DeviceForgedIntBuffer`, `DeviceUserPrimitive`, `DeviceExp`) no longer elaborate and are gone (in the history).

## What was found so far

On an AMD Ryzen 9 9950X3D (AVX-512, glibc 2.39), NumLean `689934b8`, NumLeanOpenCL `4996648`; the host alone, the
NVIDIA RTX 5070 Ti (driver 580.196.07) and PoCL on the same CPU. 143 tests per device run.

**The closed gaps stay closed.** Every input of the earlier findings is rejected when the package is built or now
agrees: a `Host.Compiled` without, by choice or with another kernel's certificate; buffers of integers whose
elements, storage and length disagree (and every storage a user can still write: u32 and u64 storage read as
`int`, i64, integers no compiled code reads, one integer read a million times, on the host and on both devices, a
device buffer swapped after its handle was made, the memo of decisions across storage kinds); a user primitive
(refused by the attribute, the semantics on the device); `nUSize := 0`; `writeFlat` past its function; a runtime
that cannot start (the program stops, exit code 1).

**The new attack surface mostly holds.** Every `LibOp` at its edges (u32 and u64 arithmetic with division by zero
and shifts by 32, 64 and `2^32 - 1`, the conversions, literals modulo the width, `ureal` of `2^63 + 2^39 + 1`,
`fma` at the triples where a `double` `fma` rounds twice, `tanh` at its extremes, small arrays of integers on the
devices) on the host and on both devices; the complex instances and the ordered scatter-add bit for bit equal to
NumLean's loops under the default, an all-kernel and an all-generic tuning table; `#eval` at build time equal to the
runner; shared operands of in-place updates kept on the host and on both devices; the exact complex tensor algebra
of the device and its scatter-add (NumLean's kernel and the hand-written one, diagonals included) bit for bit; the
coverage of fresh outputs and work-groups larger than the device.

**Findings, every device** (all layer 0 unless noted):

* **`tuning/two-settings/f64`** (gap `tuning-tables`, new): one call of the `Float64` instance (a sum, a dot, axpy,
  gemv, gemm, also at `Float32`) has other bits under `NUMLEAN_TUNING_HOST` that sends it to the generic loop than
  under one that sends it to the compiled kernel (12 of 16 methods). Lawful either way, but `Host.Tuning.current` is
  one opaque constant for the logic and the interpreter reads it from the environment: two modules elaborated under
  two settings prove two values of one term (`Certified/TuningFalse`). The `#guard` of NumLean's own
  `Tests/Kernel/Host/EvalCompiled.lean` (pinned dot bits) fails the same way under such a setting.
* **`forged/certificate-of-native-kernel`** (gap `compiled-provenance`, new): `@[kernel_extern]` computes the kernel
  with the interpreter, which calls NumLean's compiled code, prints its C, and certifies it for the kernel term as
  the logic has it. A kernel whose constant reads `fitsWord` (0 for the logic, 1 compiled) gets the C of 1 and the
  theorem of 0 (`Certified/NativeKernel`). No `implemented_by` of the user's is involved; it carries the documented
  `fitsWord` belief into a certificate of the attribute.
* `storage/nan-bytes/*`, `storage/lazy-storage/fits-word`: the documented beliefs, as before (certified).
* `forged/compiled-with-own-certificate` (*differs*: assumes the package's own `implemented_by`, the documented
  belief): a `Host.Cert` from `unsafeCast ()` makes a `Host.Compiled` whose code is anything.
* `integers/analysis-ends`: `Kernel.bound` of a five-line kernel does not end (as before).
* `config/fast-math/*` (layer 1): a package that compiles its kernels with `-ffast-math` gets other bits (as before).

**Findings on the NVIDIA RTX 5070 Ti only:**

* **`device/device-fn/literals`** (gap `device-fn`, new): `exp(0.7)`, `exp(-87.3)`, `log(3.3)`, `tanh(0.55)`, … in a
  kernel are folded by NVIDIA's compiler when it builds the kernel, with bits other than the device's `exp` at run
  time (at `Float32` 10 of 24 values: 5 of the 12 literal calls, each launched twice, 1 ulp each), which is what `devFn .exp 0.7` evaluates. `devFn` is one opaque
  function for the logic: `Certified/DeviceFnLiteral` proves `False` on this device. PoCL agrees.

Everything else on the devices holds, including `exp`, `log`, `sin`, `cos`, `tanh` of operands in a kernel against
`devFn` evaluated by the scalar kernel, and `devFn` of a host operand against an element of a device tensor.

Not testable without a proof that is false: `launchNew` with `covered := true` needs `Kernel.Covers`, a
proposition about the stores of the semantics; the device then skips the fill, but no false proof of it can be made
without `sorry`. `Kernel.runInPlace` needs `Kernel.InPlace` likewise; the shared-operand tests show that an update
never writes into a buffer that something else holds.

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
