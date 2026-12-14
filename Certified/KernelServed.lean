import Certified.KernelServedOn
import Certified.KernelServedOff

/-!
# `False`, from a constant that asks the process for a C compiler

`Host.Jit.kernelServed` is an opaque `Bool` whose compiled code says whether the JIT has code for a kernel. Its callers
prove that both branches of the answer are equal, so no value of NumLean depends on it; but the answer is a constant
of the logic, and two modules elaborated in two processes prove both.
-/

namespace Certified

theorem false_of_kernelServed : False := Bool.noConfusion (served_on.symm.trans served_off)

#print axioms false_of_kernelServed

end Certified
