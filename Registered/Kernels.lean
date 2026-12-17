import NumLeanNativeFalse.Host.Printed
import NumLeanNativeFalse.Host.LibOps
import NumLeanNativeFalse.Host.Integers
import NumLeanNativeFalse.Host.Powers
import NumLeanNativeFalse.Host.Config
import NumLeanNativeFalse.Host.HazardInit

/-!
# The kernels of the host tests, registered

`kernel_precompile` compiles the text of each with this module, for the default target and for `avx2,fma`; the program
`nativefalse-registered` launches them without the JIT. Two constants of `Printed.stagedF` are at the edge of 64 bits: the launches of
these kernels run the semantics, and clang's warning about the literals is off (`lakefile.lean`).
-/

namespace Registered

open NumLean NumLean.KernelLang NumLeanNativeFalse

section
open Printed

kernel_precompile copyK, loopHiMut, loopLoMut, cseMut, cseBranch, dynVecW, dynVecR, matIdx, divEdge, minmaxI, bigMul, emptyRead,
  hugeLits, manyParams, stagedF 0, stagedF 1, stagedF 2, stagedF 3, stagedF 4, stagedF 5, stagedF 6, stagedF 7, stagedF 8, stagedF 9,
  stagedF 10, stagedF 11, addK, subK, mulK, divK, sqrtK, expK, logK, sinK, cosK, sinCosK, exactK, mulAddK, litK at Float32, Float64

kernel_precompile copyK, loopHiMut, loopLoMut, cseMut, cseBranch, dynVecW, dynVecR, matIdx, divEdge, minmaxI, bigMul, emptyRead,
  hugeLits, manyParams, stagedF 0, stagedF 1, stagedF 2, stagedF 3, stagedF 4, stagedF 5, stagedF 6, stagedF 7, stagedF 8, stagedF 9,
  stagedF 10, stagedF 11, addK, subK, mulK, divK, sqrtK, expK, logK, sinK, cosK, sinCosK, exactK, mulAddK, litK
  at Float32, Float64 (target "avx2,fma")

end

section
open LibOps

kernel_precompile u32ops, u64ops, convs, intOfU64, LibOps.urealK, fmaK, tanhK at Float32, Float64
kernel_precompile u32ops, u64ops, convs, intOfU64, LibOps.urealK, fmaK, tanhK at Float32, Float64 (target "avx2,fma")

end

section
open Integers

kernel_precompile Integers.mulK, subNegK, divModK, minMaxK, loopK, indexK, toRealK, unsignedK, intOfK, Integers.urealK, bufK at Float32
kernel_precompile Integers.mulK, subNegK, divModK, minMaxK, loopK, indexK, toRealK, unsignedK, intOfK, Integers.urealK, bufK
  at Float32 (target "avx2,fma")

end

section
open Powers

attribute [jit_precompile Float32, Float64 (r := 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15)] powF
attribute [jit_precompile Float32, Float64 (r := 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11)] litPowF

end

kernel_precompile Config.sumLoopWide, Config.axpyWide, Config.mixWide at Float32, Float64
kernel_precompile Config.sumLoopWide, Config.axpyWide, Config.mixWide at Float32, Float64 (target "avx2,fma")

/-- The kernel with the constant of an `initialize`: registered with the value that this build read (`0` unless
`NATIVEFALSE_KERNEL_CONST` is set), plus a number that gives it a text of its own. -/
def initK : ElemKernel .real := Printed.staged (CertRoute.initC + 12345)

kernel_precompile initK at Float32

end Registered
