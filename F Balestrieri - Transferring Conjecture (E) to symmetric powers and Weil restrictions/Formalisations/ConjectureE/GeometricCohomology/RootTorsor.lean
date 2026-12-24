import ConjectureE.GeometricCohomology.RootAction
import ConjectureE.SheafLift.FibrationKummer

/-! # Cyclic torsors on the complement of the divisor -/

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

open GeometricCohomology.Ramification
variable {A : Type} [CommRing A] [Algebra k A] {s : A}

include k in
theorem etale_root [Nontrivial A] (hs : IsUnit s) (hn : 0 < n) :
    Algebra.Etale A (cover s n) ∧ Surjective (spec (algebraMap A (cover s n))) := by
  have hn' : IsUnit (n : A) := by
    rw [← map_natCast (algebraMap k A)]
    exact (isUnit_iff_ne_zero.mpr (by exact_mod_cast hn.ne' : (n : k) ≠ 0)).map _
  obtain ⟨_,he,hp⟩ := KummerCover.finite_etale_surjective n hn' hs.unit
  exact ⟨RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)
    (φ := CommRingCat.ofHom (algebraMap A (cover s n)))).mp he),hp⟩

end
end ConjectureE.SheafLift.Purity
