# NumLeanNativeFalse

Where the compiled code of NumLean, NumLeanOpenCL and NumLeanKernel differs from what its theorems say, on your
hardware.

**Lean's kernel is not affected, and neither is any proof it checks on its own.** "Native" is the point of the
name: a definition with `@[implemented_by]` or `@[extern]` has a logical body, which the theorems are about, and a
compiled one, which is C, OpenCL or unsafe Lean and which Lean does not check against the first. Where the two
disagree on some input,

* a program computes something its theorems do not describe, and
* a proof that trusts compiled code, by `native_decide`, can prove `False` (`Certified/` has such proofs). Their
  axioms show it: each depends on the axiom its `native_decide` adds.

Whether the two disagree depends on the device, its driver, the compiler and the C library. This repository is a
set of tests that look for disagreements, and a collection of what they found on the machines people ran them on.

## Run it

```
lake exe nativefalse                 all tests on the selected OpenCL device
lake exe nativefalse --list          the tests, with target, theorem and layer
lake exe nativefalse --only div      the tests whose name contains "div"
lake exe nativefalse --fuzz 2000 --seed 5000     more random kernels, from another seed
lake exe nativefalse --timeout 300   seconds per test (default 120)
lake exe nativefalse --inventory     inventory.json: what Lean's attributes show as trusted, and what has a test
```

The device is NumLeanOpenCL's: the first GPU, or the one named by `NUMLEAN_OPENCL_DEVICE` (a part of a line of
"available" in the output). Building needs no device; running does.

Every test runs in a process of its own with a time limit, so a test that hangs or dies is an outcome
(`TIMEOUT`, `CRASHED`) and the others still report.

## Report what you found

A run writes `results/<platform-device-version>.json`: every outcome, and what identifies the combination it is
about (the device and what it says of itself, the driver where we can find it, the host CPU, the C library, the
compilers, the compile flags, the revisions of all packages).

**Open a pull request that adds or replaces that one file.** If you ran with other compile flags, another
`NUMLEAN_OPENCL_FMA`, or another driver on the same device, give the file a name that says so
(`--out results/<name>.json`). Do not edit the file by hand.

## The overview

`python3 scripts/site.py` writes `_site/index.html`, one page from `results/*.json` and `inventory.json`: the runs
as a table to search, filter and tick, the tests against the ticked runs side by side and against all runs shown
as a share, each test with its description on hover and links to its code, its target and the run-time body. The workflow `.github/workflows/site.yml` rebuilds and publishes it with GitHub
Pages on every push to `main` that changes a result (set the repository's Pages source to "GitHub Actions").

## Gaps, tests and entry points

A **gap** is something believed and not proved (`NumLeanNativeFalse/Gaps.lean`). It is not one declaration: "the printed
kernel computes the semantics" involves a printer, the launch that runs its output and the theorem that says the
two agree. A gap has a claim, a kind (`attached code`, `printed code`, `believed data`, `error handling`, `model
of the device`, `analysis`), and the declarations involved, each with how it is trusted:

* `target% f`: `f` has `@[implemented_by]` or `@[extern]` or is an axiom (checked when the library is compiled);
* `trusted% f "how"`: `f` is trusted in a way Lean's attributes do not show. A printer whose output a device runs
  is ordinary safe Lean; so is a string that a backend prints (`FnSpec.prim`), a constructor whose fields a
  run-time body believes (`AnyBuf.ints`), and an attribute of a library that attaches code (`kernel_extern`).

A **test** attacks one gap. It also says the declaration it goes in through, the **theorem** a difference refutes
(`theorem% t`), its layer, and where it is written (`here%`), so the overview links to all of them. The modules
under `NumLeanNativeFalse/Kernel/` are by entry point:

| Module | Entry point | Run-time body | Theorem a difference refutes |
|---|---|---|---|
| `Kernel/RunCL32.lean` | `KernelLang.runCL32` | the printed OpenCL kernel, one launch | `KernelLang.KernelOps.run_eq` |
| `Kernel/RunS32.lean` | `KernelLang.runS32` | the printed store kernel, in the buffer of `init` | `KernelLang.StoreKernelOps.run_eq` |
| `Kernel/RunW32.lean`, `Kernel/WorkGroupRandom.lean` | `KernelLang.runW32` | the printed work-group program | `KernelLang.WKernelOps.run_eq` |
| `Kernel/Integers.lean` | `KernelLang.runCL32` | the same, at the edges of the machine integers | `KernelLang.KernelOps.run_eq` |
| `OpenCL/Scalar32.lean` | `NumLean.CLFloat32.add`, `exp`, … | one device kernel per operation | `NumLean.CLFloat32.toHost_add`, `toHost_exp`, … |

`inventory.json` lists every declaration of the libraries with `@[implemented_by]` or `@[extern]` (and every axiom)
and whether a gap with a test names it. It is a lower bound on what is trusted, for the reason above.

## Layers: what a refutation means

A test has a layer: how much of the device its claim needs.

| Layer | The claim | A refutation is |
|---|---|---|
| 0, plumbing | no floating-point arithmetic: reals are moved, integers computed, launches set up | a bug, on every device |
| 1, exact core | `+ - *`, comparisons, `min`, `max`, `abs`, negation give the host's bits | a bug, or a device that does not follow IEEE 754 |
| 2, claimed | `/` and `sqrt` give the host's bits | expected on a device without correctly rounded division |
| 3, lawful | only NumLean's rounding laws (no test yet) | a device the error bounds do not hold on |
| 4, unspecified | `exp`, `log`, `sin`, `cos` give the host's bits | expected nearly everywhere: no standard fixes these |

All NaNs are one value: IEEE 754 does not fix the sign or the payload of a NaN that an operation produces.

Today the logical model says that a device scalar *is* the host scalar, for every operation. So a refutation in
layer 4 is a proof of `False` as much as one in layer 0; the layers say how surprising it is and what would have
to change. Which layers the model should promise is the question this collection is meant to answer.

## Outcomes

`holds`: no difference on the inputs tried. `native ⊢ False` (`refuted` in a result file): a difference, with the first entries that differ.
`TIMEOUT`, `CRASHED`: the test's process did not answer, or died. A test may say that it **assumes** a hypothesis
of the launch without proving it; its refutation is then not yet a proof of `False`.

## Proofs of `False`

`Certified/` has one module per proof, `theorem … : False` by `native_decide` with no `sorry`. Building one runs
the launch **when it is compiled**, so it needs a device:

```
lake build Certified.ManyArguments     a kernel with more than 64 arguments         (every device)
lake build Certified.ForgedBuffer      an integer buffer whose storage disagrees    (every device)
lake build Certified.WorkGroupSize     a work-group larger than the device has      (devices with at most 1024)
lake build Certified.Exp               the device's exp against the host's          (nearly every device)
```

The first three use no floating-point arithmetic.

## What was found so far

On an NVIDIA RTX 5070 Ti and on PoCL (see `results/`):

* **A launch that fails goes on.** `CLBuffer.launchRaw` reports a failure (too many arguments, a work-group size
  the device does not have, mismatched arguments) by `lean_panic_fn`: a message on `stderr`, and the output buffers
  as they were. `Kernel.run` then returns uninitialised memory, `WKernel.run` its initial contents.
  Tests `runCL32/many-arguments`, `runW32/work-group-size/*`, `runW32/two-outputs`.
* **`AnyBuf.ints` does not relate its elements to its storage.** The semantics reads one, the device the other;
  with a wrong size the device reads outside its buffer. Tests `runCL32/forged-int-buffer/*`.
* **A work-group program with two outputs is launched with one**, so the arguments of the printed kernel are
  shifted. Test `runW32/two-outputs` (independence assumed).
* **The device's `exp`, `log`, `sin`, `cos` and their kin are not the host's**, and `CLFloat32.toHost_exp` says
  they are. Tests `CLFloat32/*`, proof `Certified/Exp.lean`. `+ - * /`, `neg`, `abs` and `sqrt` agree. Inside a
  printed kernel every operation, also `exp`, gives the bits of the device scalar's.
* **The integer width of a launch: no launch on integers too narrow, and one analysis that does not end.** The
  edges of 32 and 64 bits (about 10000 launches a device, with the width checked against the integers formed),
  the conversions to reals and unsigned integers, and random kernels, store kernels and work-group programs all
  hold. But the polynomial bound of a kernel (`Kernel.bound`) can take longer than anyone waits on a loop whose
  variable is multiplied by something that depends on it, and the launch asks for it first: test
  `integers/analysis-ends`, five lines. About one random kernel in 250 does the same.

## Add a test

Put it in the module of its entry point (or add a module and list it in `NumLeanNativeFalse.lean`), and name the gap it
attacks; a new gap goes into `NumLeanNativeFalse/Gaps.lean` with every declaration it involves:

```lean
mk here% "name" .plumbing Gaps.printedKernel "One sentence: what runs, and against what." do
  …                      -- an `IO Outcome`: `hostVsDevice k params ins n`, or `compare32 model device`
```

Prefer a test that needs no assumption, so that what it finds can go to `Certified/`. A float-free test (layer 0)
is worth more than one that is not: its refutation cannot be blamed on the hardware.

## Dependencies

NumLeanKernel, which brings NumLeanOpenCL and NumLean at the commits it pins; `lean-toolchain` must be theirs.
When NumLeanKernel is part of NumLean, this package will require NumLean and NumLeanOpenCL directly.
