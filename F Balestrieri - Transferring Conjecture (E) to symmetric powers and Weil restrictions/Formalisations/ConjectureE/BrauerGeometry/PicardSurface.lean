import ConjectureE.GeometricCohomology.Restriction.AffineOpen

/-! # The surface case of finite generation for the geometric Picard group -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ComplexPoints
namespace ConjectureE.BrauerGeometry.Picard
open GeometricCohomology Node.Cohomology Lefschetz.Analytic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 930000
set_option maxRecDepth 3500

/-- Finite generation of the Picard group of a smooth projective complex
surface with vanishing first real singular cohomology on its analytic points. -/
def SurfaceFinite : Prop :=
  ∀ {X : Scheme.{0}} (p : X ⟶ Spec CField) [SmoothOfRelativeDimension 2 p],
    Variety p → Subsingleton (Singular (points p) ℝ 1) →
      Module.Finite ℤ (Sheaf.H.{0} (multiplicativeGroup X) 1)

end
end ConjectureE.BrauerGeometry.Picard
