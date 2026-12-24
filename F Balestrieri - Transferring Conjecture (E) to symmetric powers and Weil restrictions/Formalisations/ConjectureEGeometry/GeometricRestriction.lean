import ConjectureEGeometry.ArithmeticLefschetz
import ConjectureEGeometry.LocalBaseChange

/-! # Restriction to geometric degree-two cohomology

Geometric restriction is pullback on étale H² with coefficients in μₙ along
the projection from the scalar extension to an algebraic closure.
-/
open CategoryTheory AlgebraicGeometry
open ConjectureEGeometry.ZeroCycles
namespace ConjectureEGeometry.EtaleBrauer
noncomputable section
universe u
variable {k : Type u} [Field k] [CharZero k] {X T : Scheme.{u}}

abbrev geomRestriction (p : X ⟶ Spec (.of k)) (n : ℕ) := rootsPullback (extensionProjection (AlgebraicClosure k) p) n 2

end
end ConjectureEGeometry.EtaleBrauer
