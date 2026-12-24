import ConjectureE.GeometricCohomology.SingularPurityNormalCharts

/-! # Purity at smooth submanifolds of codimension at least four -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Purity

open Module CategoryTheory CategoryTheory.Limits TopCat TopCat.Presheaf
open TopologicalSpace Opposite

variable {K : Type} [Field K] {X : TopCat.{0}}

open Cohomology Excision SingularSheaf
open scoped Simplicial
open Subdivision (SC deriv)
variable {n : ℕ} {Y B : TopCat.{0}}

open Filter Topology

open Metric
open scoped unitInterval
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {U V W : Opens X}

/-- Local straightening in real codimension at least c. No assumption
on the tangent dimension or on a common trivialization is needed. -/
def SmoothSupport (U : Opens X) (c : ℕ) : Prop :=
  ∀ x ∉ U, ∃ (E F : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : FiniteDimensional ℝ F),
      c ≤ finrank ℝ F ∧ Nonempty (Flat U x E F)

theorem SmoothSupport.local_three (h : SmoothSupport U 4) (K : Type) [Field K] :
    GoodLocally U K 3 := by
  intro V x hx
  by_cases hu : x ∈ U
  · exact ⟨V ⊓ U,⟨hx,hu⟩,inf_le_left,inside inf_le_right K 3⟩
  obtain ⟨E,F,_,_,_,_,_,hf,⟨c⟩⟩ := h x hu
  obtain ⟨W,hw,i,⟨b⟩⟩ := c.refine hx
  exact ⟨W,hw,i,b.large hf K⟩

theorem SmoothSupport.bijective [MetrizableSpace X] (h : SmoothSupport U 4)
    (K : Type) [Field K] (n : ℕ) (hn : n ≤ 2) :
    Function.Bijective (restrict (includeOpen U) K n) :=
  (h.local_three K).bijective (by omega)

end Node.Purity

end
end ConjectureE.GeometricCohomology
