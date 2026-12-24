import ConjectureE.GeometricCohomology.KummerPurity

/-! # Generic comparison on a common principal open -/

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

open scoped nonZeroDivisors
variable {A : Type} [CommRing A] [IsDomain A]
    {F : Type} [Field F] [Algebra A F] [IsFractionRing A F]

abbrev principal (s : A) := spec (algebraMap A (Localization.Away s))

omit [IsDomain A] in
theorem principal_range (s : A) (z : space A) :
    z ∈ Set.range (principal s) ↔ s ∉ z.asIdeal := by
  change z ∈ Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away s))) ↔ _
  rw [PrimeSpectrum.localization_away_comap_range (Localization.Away s) s]
  rfl

end
end ConjectureE.SheafLift.Purity
