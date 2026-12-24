import ConjectureE.Core.GeometricIdentity
import ConjectureEGeometry.MarkedFibreSquare

/-! # The points of the configuration open and their marked cycles -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.ProjectiveQuotient
open ConjectureEGeometry
namespace ConjectureE.Adelic.FlatDiagram
open ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra MarkedCycleFibre.algebra
  MarkedCycleFibre.finite MarkedCycleFibre.closed

variable {k σ : Type} [Field k] [NumberField k] {X V : Scheme.{0}}
    {p : X ⟶ Spec (.of k)} {s : V ⟶ Spec (.of k)} [IsProper p] [IsProper s]
    (D : FlatDiagram s p) {m : ℕ}
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)) [IsClosedImmersion i] (j : Fin m)

/-- The actual ordered quotient with distinct coordinates, together
with its finite étale cover obtained by remembering one coordinate. -/
def ConfigurationOpen : Prop :=
  ∃ (o : (globalConfiguration p (i := i) (Fin m)).toScheme ⟶ V)
    (w : ((ProjectiveQuotient.projection p (i := i) j) ⁻¹ᵁ
      globalConfiguration p (i := i) (Fin m)).toScheme ⟶ D.source),
    IsOpenImmersion o ∧ o ≫ s = configurationStructure p (i := i) (Fin m) ∧
    IsPullback w (markedConfigurationMap p (i := i) j) D.left o ∧
    w ≫ D.right = configurationEvaluation p (i := i) j

end
end ConjectureE.Adelic.FlatDiagram
