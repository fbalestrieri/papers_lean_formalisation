import ConjectureEGeometry.PrincipalBaseChangeAllCurves

/-! # Noetherianity of a scheme finite over a curve

A finite morphism is quasi-compact and locally of finite type. These two
properties give compactness and local Noetherianity of the source over a
Noetherian curve.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ConjectureEGeometry.PrincipalOrders ConjectureEGeometry.PrincipalBaseChange
open ConjectureEGeometry.ZeroCycles
namespace ConjectureEGeometry.EtaleCurvePullback
noncomputable section
universe u
variable {C : Curve.{u}} {Z : Scheme.{u}} (f : Z ⟶ C.scheme) [IsFinite f]

include f in
theorem sourceNoetherian : IsNoetherian Z where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian f
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace f

end
end ConjectureEGeometry.EtaleCurvePullback
