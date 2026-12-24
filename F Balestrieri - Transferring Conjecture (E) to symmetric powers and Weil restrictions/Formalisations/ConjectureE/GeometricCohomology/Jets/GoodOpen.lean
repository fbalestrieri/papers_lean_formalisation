import ConjectureE.GeometricCohomology.Jets.RelativeCoordinates

/-! # The graph over the good open -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
namespace Analytification
variable {X Y S T : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open ProjectiveSpace AuxiliaryProduct Monic.Parameters
attribute [local instance] MvPolynomial.gradedAlgebra

variable {m n d r : ℕ} {j : X ⟶ Proj (projGrading ℂ n)} {p : X ⟶ Spec CField}

open TopologicalSpace Metric

theorem chart_contractible {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] (C : OpenPartialHomeomorph E M) {x : M} (hx : x ∈ C.target) :
    (𝓝 x).HasBasis (fun s : Set M => s ∈ 𝓝 x ∧ ContractibleSpace s) id := by
  rw [Filter.hasBasis_self]
  intro V hV
  have hm := C.map_target hx
  have hd : V ∈ 𝓝 (C (C.symm x)) := by rwa [C.right_inv hx]
  obtain ⟨R,hR,hr⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (C.open_source.mem_nhds hm) ((C.continuousAt hm).preimage_mem_nhds hd))
  refine ⟨C '' ball (C.symm x) R,?_,?_,Set.image_subset_iff.mpr (fun z hz => (hr hz).2)⟩
  · have H := C.image_mem_nhds hm (ball_mem_nhds _ hR)
    rwa [C.right_inv hx] at H
  · have h : ball (C.symm x) R ⊆ C.source := fun z hz => (hr hz).1
    exact (C.homeomorphOfImageSubsetSource h rfl).contractibleSpace_iff.mp
      ((convex_ball _ _).contractibleSpace ⟨_,mem_ball_self hR⟩)

end Analytification

end
end ConjectureE.GeometricCohomology.Jet
