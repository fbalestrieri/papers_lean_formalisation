import ConjectureE.GeometricCohomology.RootLocalization

/-! # The cyclic action on the root chart -/

open scoped nonZeroDivisors
namespace ConjectureE.GeometricCohomology.Ramification
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 820000
set_option maxRecDepth 3500

variable {k K F L E M : Type} [Field k] [Field K] [Field F] [Field L] [Field E] [Field M]
    {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

variable {s : A} {n : ℕ} [Algebra k A]

theorem unit_coordinate (hu : IsUnit s) (hn : 0 < n) : IsUnit (coordinate s n) := by
  rw [← isUnit_pow_iff hn.ne',power_coordinate]
  exact hu.map _

end
end ConjectureE.GeometricCohomology.Ramification
