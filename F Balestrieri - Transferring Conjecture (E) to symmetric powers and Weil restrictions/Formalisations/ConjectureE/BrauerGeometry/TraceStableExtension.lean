import ConjectureE.BrauerGeometry.TraceNonempty
import ConjectureE.BrauerGeometry.Resolution
import ConjectureE.SymmetricModels.IncidenceFlat

/-! # Stabilizing a symmetric quotient by a projective plane -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.GeometricModels

open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 740000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    {F E k : Type} [Field F] [Field E] [Field k]
open Symmetric EtaleBrauer NumberField ProjectiveQuotient AuxiliaryIncidence
attribute [local instance] MvPolynomial.gradedAlgebra
variable [NumberField k] {p : X ⟶ space k} [IsProper p] {σ : Type}
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]
    {m d : ℕ} {l : Fin m}

open BrauerGeometry.Trace
open ComparisonTheory.Enlarge GeometricCohomology SmoothDimension

/-- A fixed projective embedding and a choice of marking give a model
whose marked closure is flat. No system of adelic points is needed. -/
theorem resolution_of_positive [Nontrivial X] (l : Fin m) (hp : Variety p) (hm : 2 ≤ m) :
    Nonempty (MarkedResolution p i l) :=
  BrauerGeometry.Incidence.nonempty p i l hp (ordered_nonempty hp hm) BrauerGeometry.Resolution.strong

local notation "W" => globalConfiguration p (i := i) (Fin m)
local notation "C" => configurationStructure p (i := i) (Fin m)

theorem positive_configuration (M : MarkedResolution p i l)
    (hp : Variety p) (hw : Nonempty (W).toScheme) :
    Smooth C ∧ IsSeparated C ∧
    Nonempty (Symmetric.Ordered p C (Fin m)) := by
  haveI := M.variety.smooth
  refine ⟨?_,?_,⟨Symmetric.Atlas.system p M hp hw⟩⟩
  · rw [← M.ho]
    infer_instance
  rw [← M.ho]
  infer_instance

end
end ConjectureE.GeometricModels
