import Misconfigured.Cases
import MisconfiguredGcc.Kernels

/-! The program `nativefalse-gcc`: one kernel of `MisconfiguredTemplate`, registered by `MisconfiguredGcc.Kernels`, against the semantics. -/

def main : List String → IO UInt32 := Misconfigured.program
