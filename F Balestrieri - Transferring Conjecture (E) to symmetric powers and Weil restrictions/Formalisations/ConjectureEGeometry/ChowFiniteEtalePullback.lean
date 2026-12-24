import ConjectureEGeometry.ChowEtaleCurveComponents

/-! # Finiteness of the components of a scheme finite over a curve

The source is Noetherian, so its underlying space has only finitely many
irreducible components.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ConjectureEGeometry.PrincipalOrders ConjectureEGeometry.PrincipalBaseChange
open ConjectureEGeometry.ZeroCycles
namespace ConjectureEGeometry.EtaleCurvePullback
noncomputable section
universe u

section Curve
variable {C : Curve.{u}} {Z : Scheme.{u}} (f : Z ⟶ C.scheme) [IsFinite f]

include f in
abbrev componentsFinite : Fintype (irreducibleComponents Z) := by
  haveI := sourceNoetherian f
  exact NoetherianSpace.finite_irreducibleComponents.fintype

end Curve

end
end ConjectureEGeometry.EtaleCurvePullback
