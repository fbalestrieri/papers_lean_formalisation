import Mathlib.Topology.Subpath

/-! # Locally constant continuation from a dense open with connected local intersections -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open CategoryTheory Topology Filter
open scoped unitInterval
namespace Meridian
variable {B X Y Z G : Type} [TopologicalSpace B] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] [Group G]

/-- The trace of arbitrarily small neighbourhoods is nonempty and path
connected. In particular the map has dense image. -/
def ConnectedBasis (j : X → B) : Prop :=
  ∀ b : B, ∀ A ∈ 𝓝 b, ∃ V ∈ 𝓝 b, V ⊆ A ∧ IsPathConnected (j ⁻¹' V)

variable {j : X → B} {b : B} {A : Set B}

theorem ConnectedBasis.meet (h : ConnectedBasis j) (ha : A ∈ 𝓝 b) :
    ∃ x, j x ∈ A := by
  obtain ⟨_,_,hv,hp⟩ := h b A ha
  obtain ⟨x,hx⟩ := hp.nonempty
  exact ⟨x,hv hx⟩

end Meridian

end
end ConjectureE.GeometricCohomology.Jet
