import Misconfigured.Cases
import MisconfiguredContract.Kernels

/-! The program `nativefalse-contract`: one kernel of `MisconfiguredTemplate`, registered by `MisconfiguredContract.Kernels`, against the semantics. -/

def main : List String → IO UInt32 := Misconfigured.program
