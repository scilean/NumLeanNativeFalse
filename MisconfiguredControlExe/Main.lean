import Misconfigured.Cases
import Misconfigured.Kernels

/-! The program `nativefalse-control`: one kernel of `MisconfiguredTemplate`, registered by `Misconfigured.Kernels`, against the semantics. -/

def main : List String → IO UInt32 := Misconfigured.program
