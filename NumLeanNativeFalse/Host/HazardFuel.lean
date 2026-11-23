import NumLean

/-!
# A definition whose closure has more than a million constants

`@[kernel_extern]` walks the definitions a kernel reaches (`Host.Attr.runtimeHazards`) with a fuel of `1000000`
steps, one per constant taken from its list, and returns what it found when the fuel runs out. `fuelChain` declares
`fuelN` definitions `fuelC_j`, each a list of the same `fuelN` constants `fuelP_k`, and `fuelBig`, the list of the
`fuelC_j`: walking `fuelBig` takes about `fuelN ^ 2` steps. The definitions are not compiled (they are only reached
from a proof); the value of every `fuelC_j` is one shared expression.
-/

namespace NumLeanNativeFalse.CertRoute

open Lean Elab Command

/-- The number of constants: `1100 ^ 2 > 1000000`. -/
def fuelN : Nat := 1100

elab "fuel_chain" : command => do
  let n := fuelN
  let nat := mkConst ``Nat
  for k in [0:n] do
    let name := `NumLeanNativeFalse.CertRoute.fuelP ++ Name.mkSimple s!"p{k}"
    liftCoreM <| addDecl (.defnDecl (mkDefinitionValEx name [] nat (mkNatLit k) .abbrev .safe [name]))
  let nilE := mkApp (mkConst ``List.nil [0]) nat
  let consE := mkApp (mkConst ``List.cons [0]) nat
  let list := (List.range n).foldr (init := nilE) fun k acc =>
    mkApp2 consE (mkConst (`NumLeanNativeFalse.CertRoute.fuelP ++ Name.mkSimple s!"p{k}")) acc
  let listTy := mkApp (mkConst ``List [0]) nat
  for j in [0:n] do
    let name := `NumLeanNativeFalse.CertRoute.fuelC ++ Name.mkSimple s!"c{j}"
    liftCoreM <| addDecl (.defnDecl (mkDefinitionValEx name [] listTy list .abbrev .safe [name]))
  let nilL := mkApp (mkConst ``List.nil [0]) listTy
  let consL := mkApp (mkConst ``List.cons [0]) listTy
  let big := (List.range n).foldr (init := nilL) fun j acc =>
    mkApp2 consL (mkConst (`NumLeanNativeFalse.CertRoute.fuelC ++ Name.mkSimple s!"c{j}")) acc
  let name := `NumLeanNativeFalse.CertRoute.fuelBig
  liftCoreM <| addDecl (.defnDecl (mkDefinitionValEx name [] (mkApp (mkConst ``List [0]) listTy) big .abbrev .safe [name]))

fuel_chain

end NumLeanNativeFalse.CertRoute
