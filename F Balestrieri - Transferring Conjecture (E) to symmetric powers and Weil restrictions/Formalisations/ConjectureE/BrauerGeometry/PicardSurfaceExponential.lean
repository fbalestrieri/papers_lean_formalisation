import ConjectureE.BrauerGeometry.PicardAlgebraic
import ConjectureE.BrauerGeometry.PicardBoundary
import ConjectureE.BrauerGeometry.PicardPeriods
import ConjectureE.BrauerGeometry.PicardSurface

/-! # Picard finiteness through the integral exponential obstruction -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.BrauerGeometry.Picard
open Infinitesimal SheafLift SheafLift.Purity TopologicalSpace ChowFiniteOrder Divisor
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 890000
set_option maxRecDepth 3500

variable {X Y S T V U : Scheme.{0}} {k K F L σ : Type} [Field k] [Field K] [Field F] [Field L]

open ConjectureEGeometry.ComplexPoints ConjectureEGeometry.AuxiliaryTopology
open GeometricCohomology GeometricCohomology.Jet.Analytification Lefschetz.Cartan Lefschetz.Analytic
open Topology Filter Hypersurface
open Pic.Frame

variable {p : X ⟶ Spec CField} {z : Pic.Rep X} {A B : Pic.Frame z}

open Logarithm GeometricCohomology.Node.Cohomology

theorem finite_of_cocycle [SmoothOfRelativeDimension 2 p] (hp : Variety p)
    (hc : CocycleZero p) : Module.Finite ℤ (Pic.H X) := by
  obtain ⟨n,j,hj,h⟩ := hp.projective
  haveI := hp.integral p
  haveI := hp.proper p
  haveI := hp.smooth
  haveI := Projection.factorial_stalk p
  haveI := compact j h
  haveI := Connected.path_connected p
  haveI := finite_periods hp
  refine finite_relation (Links p) (links p) (fun u v => u.sub v) ?_
  rintro _ ⟨z,P,rfl,⟨w⟩⟩
  exact algebraic_triviality 2 h P (w.trivial hc)

/-- For a complex surface it suffices to show that finite additive
holomorphic cocycles are coboundaries. -/
theorem surface_of_cocycle
    (hc : ∀ {X : Scheme.{0}} (p : X ⟶ Spec CField) [SmoothOfRelativeDimension 2 p],
      Variety p → Subsingleton (Singular (points p) ℝ 1) → CocycleZero p) : SurfaceFinite := by
  intro X p _ hp h
  exact finite_of_cocycle hp (hc p hp h)

end
end ConjectureE.BrauerGeometry.Picard
