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

It depends on **NumLeanOpenCL `kernel-port`** and the NumLean it is built on (`a75bfca7`: `master` and
`KernelOps.runNewCovered`). NumLeanOpenCL requires NumLean from a local path until that branch is merged, so
`lakefile.lean` requires NumLean itself, first, and that requirement wins. Two backends are under test: the host,
where `@[kernel_extern]` compiles a kernel to C, and the OpenCL device, where NumLeanOpenCL launches the OpenCL
that NumLean prints.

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
are skipped. Every test runs in a process of its own with a time limit, so a test that hangs or dies is an outcome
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
from the kernel and compiled into the C of the module that tags it. Everything around it (the test that picks
32-bit or 64-bit integers, with or without bounds tests, or the semantics) is proved. NumLean's storage is
`Buffer` (bytes, `ByteRepr`) addressed by machine words; its run-time bodies are C (`Storage/Internal/Native.lean`)
or unsafe Lean, each sound under an assumption in its docstring.

So the attack surface moved: no device, no driver, no launch that fails. What is left is what the trusted code
**believes about its inputs**, the **text it prints**, and **how that text is compiled**:

| Gap (`Gaps.lean`) | Kind | The belief |
|---|---|---|
| `printed-c` | printed code | the C printed for a kernel computes the kernel's semantics |
| `user-primitive` | believed data | the C template of every primitive (`FnSpec.prim`) computes its meaning |
| `compiled-provenance` | believed data | every `Host.Compiled` reaching a launch was made by the attribute |
| `int-buffer-storage` | believed data | the integers the C reads are the ones the semantics reads, and are inside the buffer |
| `machine-integers` | analysis | the machine integers chosen for a launch behave like `Int`, and choosing them ends |
| `compile-flags` | configuration | the C of a kernel is compiled without contraction or reassociation |
| `wide-build` | configuration | the build of a kernel for AVX-512 gives the bits of the plain build |
| `float-bytes` | attached code | the bytes stored for a float are the bytes of its `toBits` |
| `element-size` | believed data | the element size the compiled `Buffer` reads multiply by is the element's size |
| `storage-in-memory` | attached code | every storage has fewer elements than a machine word addresses |
| `write-flat-range` | attached code | `HasFlatRepr.writeFlat` writes only what its logical body writes |
| `device-text` | printed code | the OpenCL printed for a kernel, launched by NumLeanOpenCL, computes its semantics |
| `refused-launch` | error handling | a device that refuses or cannot run a launch stops the program |
| `fresh-output` | analysis | an output not filled before a launch is stored entirely by it |
| `launch-memo` | believed data | the decisions and the text kept for a kernel are the launched kernel's |
| `device-scalar` | model of the device | a floating-point operation on the device gives the host's bits |

NumLeanOpenCL states its trusted base once, in `NumLeanOpenCL/Kernel/Run.lean`: that one launch of the text of
`Kernel.toOpenCL k`, bound as `DevPlan.launch` binds it, stores what `Kernel.evalTensor` computes at `CL K`. It
rests on NumLean's code generator, an unproved coverage analysis (`Kernel.coversOut`), the memo of decisions per
kernel object and launch numbers, the header rewrite `packText`, a second binding in C (`kfast`), and the device.

A pattern runs through the findings: NumLean states its assumptions for **its own** values (the attribute's
`Host.Compiled`, its own primitives, `Buffer` and `Array`), but the structures and classes are **open**
(`Host.Compiled`, `FnSpec`, `AnyBuf.ints`, `ByteRepr`, `ArrayType`), so the trust extends to whatever a user
builds with them.

## Tests and layers

A test attacks one gap. It also names the declaration it goes in through (`target%`, checked to carry
`@[implemented_by]` or `@[extern]`; `trusted% f "how"` for something trusted another way), the theorem a
difference refutes (`theorem%`), its layer, and where it is written (`here%`).

| Module | What |
|---|---|
| `Host/Printed.lean` | hand-written kernels (integers, loops, small arrays, literals, 62 parameters) and one real operation per kernel, at `Float32` and `Float64`, against the semantics; a primitive made by a user |
| `Host/Integers.lean` | the edges of 32 and 64 bits, about 10000 launches, with the width the test of a launch allows checked against the integers formed; the analysis that does not end |
| `Host/Fuzz*.lean` | 250 random float-free seeds (222 kernels compiled), built when the package is built (`fuzz_kernels`, `FuzzCmd.lean`) |
| `Host/Config.lean`, `Misconfigured/` | a kernel's second build for AVX-512; kernels tagged in a library compiled with `-ffast-math` |
| `Host/Forged.lean` | a `Host.Compiled` made by hand; buffers of integers whose elements, storage and length disagree |
| `Storage.lean` | the bytes of a NaN, an element size without a law, a storage not in memory, a block written past its function |
| `Device/Printed.lean` | the host kernels, the integer sweeps and 200 random kernels made at run time, on the device; one real operation per kernel |
| `Device/Launch.lean` | forged buffers on the device, work-groups larger than the device has (from zeros and into fresh outputs), a second output, a runtime that cannot start |
| `Device/Scalar.lean` | the device scalar `CLFloat32` against the host's, operation by operation |

| Layer | The claim | A refutation is |
|---|---|---|
| 0, plumbing | no floating-point arithmetic | a bug, on every machine |
| 1, exact core | `+ - *`, comparisons, `min`, `max`, `abs`, negation give the semantics' bits | a bug, or C compiled with flags that break IEEE 754 |
| 2, correctly rounded | `/`, `sqrt`, an unfused `a * b + c` | the same; contraction breaks it |
| 3, lawful | only NumLean's rounding laws (no test yet) | a CPU the error bounds do not hold on |
| 4, unspecified | `exp`, `log`, `sin`, `cos`, NaN payloads | expected somewhere: no standard fixes these |

On the host both sides of a comparison run on the same CPU and call the same C library, so even layer 4 is
expected to agree; a difference there would be the C compiler's (a call replaced, two calls merged).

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

`Certified/` has one module per proof, `theorem … : False` by `native_decide` with no `sorry`. Each runs on every
machine (layer 0):

```
lake build Certified.ForgedCompiled     a Host.Compiled made by hand
lake build Certified.ForgedIntBuffer    a buffer of integers whose elements and storage disagree
lake build Certified.UserPrimitive      a primitive whose meaning is 1 and whose C text is 0
lake build Certified.NaNBytes           the bytes of a negated NaN: memcpy against core's toBits
lake build Certified.ElementSize        a ByteRepr whose nUSize is 0
lake build Certified.FitsWord           a lawful ArrayType whose storage is not in memory
lake build Certified.WriteFlat          writeFlat calls its function past its domain
```

Three more run the selected OpenCL device **when they are compiled**:

```
lake build Certified.DeviceForgedIntBuffer   the forged buffer of integers, read on the device     (every device)
lake build Certified.DeviceUserPrimitive     the primitive whose text is 0, printed as OpenCL       (every device)
lake build Certified.DeviceExp               the device's exp against the host's                    (nearly every device)
```

## What was found so far

On an AMD Ryzen 9 9950X3D (AVX-512, glibc 2.39), NumLean `2a7cb368` and `a75bfca7`:

* **The code generator holds.** Every hand-written kernel, every real operation at both precisions (also `exp`,
  `log`, `sin`, `cos`, `sin` and `cos` of one argument), the edges of the machine integers with the width checked,
  222 compiled random kernels, and the AVX-512 builds agree with the semantics bit for bit. No random kernel's
  analysis hung when the package was built (28 of 250 are refused by the attribute: no bound of their integers).
* **The trust extends past NumLean's own values** (all layer 0, all certified): `Host.Compiled`, `FnSpec`, and
  `AnyBuf.ints`/`u32s` are public, and the compiled code believes their fields; `ByteRepr.nUSize` has no law;
  `fitsWord` is `true` for a lawful `ArrayType` not in memory; `HasFlatRepr.writeFlat` is public and its loop has no
  bounds test.
* **`Bytes.writeFloat` lets a NaN's sign through.** Core Lean's `toBits` gives one NaN for every NaN, so core
  observes no payload; NumLean's `memcpy` into a `ByteArray` keeps it, and the bytes can be read back.
* **A buffer of integers longer than its storage is read past its end** without bounds tests (the analysis
  believes the length): garbage, or a crash. Not deterministic, so not certified.
* **`-ffast-math` in the package that tags a kernel** breaks contraction, reassociation, the NaN test and signed
  zero. NumLean's README asks for its flags; nothing checks them.
* **On the devices** (NVIDIA RTX 5070 Ti, driver 580.196.07; PoCL on the same CPU), NumLeanOpenCL `310d2d8`: the
  printed OpenCL holds on the host kernels, about 9000 integer launches at the edges and 200 random kernels, and
  `+ - * /`, `sqrt` and an unfused `a * b + c` give the host's bits. The findings of the earlier OpenCL backend are
  gone: a kernel of 62 parameters runs (the integers are packed), a second output no longer shifts the arguments,
  and work-groups larger than the device has (2048, 4096 on a device of 1024) give the right sums, also into a
  fresh output. The forged buffer of integers and the primitive made by a user prove `False` on the device as on
  the host; a buffer of integers longer than its storage is read past its end (garbage on the GPU, a crash on PoCL).
  The device's `exp`, `log`, `sin`, `cos`, `tan` and their kin differ from the host's in the last bit, and
  `CLFloat32.toHost_exp` says they do not (`Certified/DeviceExp.lean`).
* **A runtime that cannot start computes on** (`device/runtime-cannot-start`): with a device selector that matches
  no device, NumLeanOpenCL reports every failure with `lean_panic_fn` (a message and a default value), and a copy
  comes back with other values instead of stopping the program.
* **An analysis that does not end** (`integers/analysis-ends`): the bound of a five-line kernel. With the
  attribute computing it when a module is compiled, it is a build that does not end, not a wrong result.

Known and not tested here: NumLean's tuning tables are read when a program starts (`NUMLEAN_TUNING`,
`NUMLEAN_TUNING_HOST`, a cache keyed by the CPU) into an opaque constant, and the dispatch they drive between the
generic loops and the compiled kernels is proved to satisfy the rounding laws, not to give the same bits. One
process cannot contradict itself this way, but two modules built under different tuning can prove incompatible
facts with `native_decide`.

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
