import ConjectureE.GeometricCohomology.RootGenerator

/-! # The direct image of roots of unity from a dense open -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Boundary
open LowDegree
open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 720000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

open TopologicalSpace
variable {k : Type} [Field k]

variable [NeZero n] {ζ : k}

theorem changed_nonempty [IsIntegral Y] [Nonempty X] (j : X ⟶ Y)
    [IsOpenImmersion j] (V : Y.Etale) [Nonempty V.left] : Nonempty (changed j V).left := by
  haveI := V.prop
  let u : V.left ⟶ Y := V.hom
  haveI : Etale u := V.prop
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := nonempty_preirreducible_inter
    u.isOpenMap.isOpen_range j.isOpenEmbedding.isOpen_range
    (Set.range_nonempty u) (Set.range_nonempty j)
  have he : x ∈ Set.range (pullback.fst V.hom j) := by
    rw [Scheme.Pullback.range_fst]
    exact hx
  obtain ⟨a,_⟩ := he
  exact ⟨a⟩

end
end ConjectureE.SheafLift.Boundary
