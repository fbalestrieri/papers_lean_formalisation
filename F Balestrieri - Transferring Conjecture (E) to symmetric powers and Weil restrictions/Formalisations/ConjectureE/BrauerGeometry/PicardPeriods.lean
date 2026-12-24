import ConjectureE.BrauerGeometry.PicardLogarithm
import ConjectureE.ComparisonTheory.GodementComparison
import ConjectureE.ComparisonTheory.FiniteBetti

/-! # Finite generation of the integral obstruction group -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ComplexPoints
namespace ConjectureE.BrauerGeometry.Picard
open GeometricCohomology GeometricCohomology.Jet.Analytification Lefschetz.Cartan Lefschetz.Analytic
open Topology Filter Complex
open GeometricCohomology.Godement
namespace Logarithm
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 930000
set_option maxRecDepth 3500

open GeometricCohomology.Lefschetz GeometricCohomology.Jet.SingularAdic GeometricCohomology.Node.Cohomology
attribute [local instance high] Submodule.module Submodule.Quotient.module

theorem finite_periods {X : Scheme.{0}} {p : X ⟶ Spec CField}
    [SmoothOfRelativeDimension 2 p] (hp : Variety p) :
    Module.Finite ℤ ((periods (Pt p)).H 2) := by
  obtain ⟨r,j,hj,h⟩ := hp.projective
  haveI := compact j h
  haveI := hausdorff j h
  obtain ⟨a,_⟩ := smooth_atlas p 2
  haveI := integral_finite (points p) a.contractible 1
  haveI := integral_finite (points p) a.contractible 2
  haveI := Integral.finite_singular (X := points p) (n := 1)
  let e := Co.singularEquiv (X := points p) a.contractible 2 ℤ
  exact Module.Finite.of_injective e.toAddMonoidHom.toIntLinearMap e.injective

end
end Logarithm
end ConjectureE.BrauerGeometry.Picard
