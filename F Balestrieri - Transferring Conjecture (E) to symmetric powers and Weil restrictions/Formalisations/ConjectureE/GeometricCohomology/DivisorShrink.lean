import ConjectureE.GeometricCohomology.GenericGlue

/-! # Shrinking an étale chart along a smooth principal divisor -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Purity
open SliceTest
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

open TopologicalSpace Divisor
variable {k : Type} [Field k] [CharZero k]

open scoped TensorProduct nonZeroDivisors
variable {A B : Type} [CommRing A] [CommRing B]

theorem basic_near {U : Set (space A)} (ho : IsOpen U) {t : space A} (ht : t ∈ U) :
    ∃ r : A, r ∉ t.asIdeal ∧ Set.range (principal r) ⊆ U := by
  obtain ⟨_,⟨r,rfl⟩,hr,he⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (a := t) ht ho
  exact ⟨r,hr,fun z hz => he ((principal_range r z).mp hz)⟩

end
end ConjectureE.SheafLift.Purity
