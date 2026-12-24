import ConjectureE.GeometricCohomology.SpreadEtale

/-! # Local maps at a prime parameter -/

open scoped nonZeroDivisors
namespace ConjectureE.GeometricCohomology.Ramification
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 820000
set_option maxRecDepth 3500

variable {k K F L E M : Type} [Field k] [Field K] [Field F] [Field L] [Field E] [Field M]
    {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

variable [IsDomain A] [IsNoetherianRing A] [IsDomain B]
    [Algebra A F] [IsFractionRing A F] [Algebra B L] [IsFractionRing B L]

omit [IsNoetherianRing A] in
theorem local_fraction (p : Ideal A) [p.IsPrime] (F : Type) [Field F] [Algebra A F]
    [IsFractionRing A F] : ∃ (_ : Algebra (Localization.AtPrime p) F)
      (_ : IsScalarTower A (Localization.AtPrime p) F), IsFractionRing (Localization.AtPrime p) F := by
  let R := Localization.AtPrime p
  have hu (x : p.primeCompl) : IsUnit (algebraMap A F x.val) :=
    IsLocalization.map_units F (⟨_,p.primeCompl_le_nonZeroDivisors x.property⟩ : A⁰)
  let v : R →+* F := IsLocalization.lift hu
  letI : Algebra R F := v.toAlgebra
  haveI : IsScalarTower A R F := IsScalarTower.of_algebraMap_eq fun x =>
    (IsLocalization.lift_eq (S := R) hu x).symm
  exact ⟨inferInstance,inferInstance,IsFractionRing.isFractionRing_of_isLocalization _ _ _
    p.primeCompl_le_nonZeroDivisors⟩

end
end ConjectureE.GeometricCohomology.Ramification
