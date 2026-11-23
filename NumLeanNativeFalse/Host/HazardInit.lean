import NumLean

/-!
# A constant read by an `initialize`

`initC` is what a program reads from its environment when it starts (`NATIVEFALSE_KERNEL_CONST`, `0` when unset),
as NumLean's own tuning tables are (`Host.Tuning.current`). For the logic it is one opaque constant, whose value it
does not know. It is in a module of its own: the initializer of a module runs when another module imports it (the
interpreter of the elaborator, a program), not in the module itself.
-/

namespace NumLeanNativeFalse.CertRoute

/-- **A kernel constant from the environment**: `NATIVEFALSE_KERNEL_CONST` as an integer, `0` when unset. -/
initialize initC : Int ← do
  return match (← IO.getEnv "NATIVEFALSE_KERNEL_CONST") with
    | some s => s.toInt?.getD 0
    | none => 0

end NumLeanNativeFalse.CertRoute
