# NumLeanFalse

Attempts to prove `False` from the trusted run-time code of NumLean, NumLeanOpenCL and NumLeanKernel, on your
hardware.

A definition with `@[implemented_by]` or `@[extern]` has two bodies. The logical one is what the theorems are
about. The one that runs is C, OpenCL or unsafe Lean, and Lean does not check it against the logical one. When
the two disagree on some input, a theorem that holds by `rfl` is false of what runs, and `native_decide` turns the
disagreement into a proof of `False`.

Whether they disagree depends on the device, its driver, the compiler and the C library. This repository is a set
of tests that look for disagreements, and a collection of what they found on the machines people ran them on.

## Run it

```
lake exe numleanfalse                 all tests on the selected OpenCL device
lake exe numleanfalse --list          the tests, with target, theorem and layer
lake exe numleanfalse --only div      the tests whose name contains "div"
lake exe numleanfalse --fuzz 2000 --seed 5000     more random kernels, from another seed
lake exe numleanfalse --timeout 300   seconds per test (default 120)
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

## How the tests are grouped

One module per **target** under `NumLeanFalse/`: the declaration whose run-time body is run. A test says

* the **theorem** that a difference refutes (`theorem% t` fails to compile unless `t` is a theorem);
* **what it goes after**, in a few words; tests of one weakness use the same words, so the overview can group
  by it;
* where it is written (`here%`), so the overview links to its code, to the target and to the run-time body.

`target% f` fails to compile unless `f` has `@[implemented_by]` or `@[extern]` or is an axiom.

**Not everything trusted has such an attribute.** A printer whose output a device runs is ordinary safe Lean; so
is a string that a backend prints (`FnSpec.prim`), a constructor whose fields a run-time body believes
(`AnyBuf.ints`), and an attribute of a library that attaches code (NumLeanKernel's `kernel_extern`). A test names
such a target with `trusted% f "how it is trusted"`, which checks only that `f` exists.

`lake exe numleanfalse --inventory` writes `inventory.json`: every declaration of the libraries that Lean's
attributes show as trusted, and how many tests target it. It is the list the tests are measured against, and it is
a lower bound, for the reason above.

| Module | Target | Run-time body | Theorem a difference refutes |
|---|---|---|---|
| `Kernel/RunCL32.lean` | `KernelLang.runCL32` | the printed OpenCL kernel, one launch | `KernelLang.KernelOps.run_eq` |
| `Kernel/RunS32.lean` | `KernelLang.runS32` | the printed store kernel, in the buffer of `init` | `KernelLang.StoreKernelOps.run_eq` |
| `Kernel/RunW32.lean` | `KernelLang.runW32` | the printed work-group program | `KernelLang.WKernelOps.run_eq` |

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

`holds`: no difference on the inputs tried. `REFUTED`: a difference, with the first entries that differ.
`TIMEOUT`, `CRASHED`: the test's process did not answer, or died. A test may say that it **assumes** a hypothesis
of the launch without proving it; its refutation is then not yet a proof of `False`.

## Proofs of `False`

`Certified/` has one module per proof, `theorem … : False` by `native_decide` with no `sorry`. Building one runs
the launch **when it is compiled**, so it needs a device:

```
lake build Certified.ManyArguments     a kernel with more than 64 arguments         (every device)
lake build Certified.ForgedBuffer      an integer buffer whose storage disagrees    (every device)
lake build Certified.WorkGroupSize     a work-group larger than the device has      (devices with at most 1024)
```

None of the three uses floating-point arithmetic.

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
* **The integer analysis of a launch can take very long** on a loop that assigns a variable under a wide clamp:
  a random store kernel in `runS32/random-stores/151` does not get a width in a minute.
* `+ - * /`, `sqrt`, comparisons and the absence of contraction agree with the host on both devices; `exp`, `log`,
  `sin`, `cos` do not, on either.
* 200 random float-free kernels (about 1800 launches) and 150 random store kernels: no difference.

## Add a test

Put it in the module of its target (or add a module for a new target and list it in `NumLeanFalse.lean`):

```lean
mk here% "name" .plumbing "what it goes after" "One sentence: what runs, and against what." do
  …                      -- an `IO Outcome`: `hostVsDevice k params ins n`, or `compare32 model device`
```

Prefer a test that needs no assumption, so that what it finds can go to `Certified/`. A float-free test (layer 0)
is worth more than one that is not: its refutation cannot be blamed on the hardware.

## Dependencies

NumLeanKernel, which brings NumLeanOpenCL and NumLean at the commits it pins; `lean-toolchain` must be theirs.
When NumLeanKernel is part of NumLean, this package will require NumLean and NumLeanOpenCL directly.
