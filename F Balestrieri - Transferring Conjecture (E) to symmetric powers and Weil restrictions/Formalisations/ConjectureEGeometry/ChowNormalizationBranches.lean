import ConjectureEGeometry.ChowNormalizationDegrees
import Mathlib.RingTheory.Localization.AtPrime.Extension

/-! # Primes over a maximal ideal and localization

For an integral extension, localizing at a maximal ideal of the base
identifies the primes above it with the maximal ideals of the localized
algebra. This correspondence preserves residue degrees.
-/
open CategoryTheory AlgebraicGeometry
namespace ConjectureEGeometry.ChowFiniteOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
universe u

section Localization
open IsLocalization.AtPrime
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
  (P : Ideal A) [P.IsMaximal] (T C : Type u) [CommRing T] [CommRing C] [Algebra A T]
  [IsLocalization.AtPrime T P] [IsLocalRing T] [Algebra T C] [Algebra.IsIntegral T C]
  [Algebra B C] [IsLocalization (Algebra.algebraMapSubmonoid B P.primeCompl) C]
  [Algebra A C] [IsScalarTower A B C] [IsScalarTower A T C]

def primesOverToBranches : P.primesOver B ≃ MaximalSpectrum C where
  toFun Q := by
    let J := Q.val.map (algebraMap B C)
    haveI : J.IsPrime := isPrime_map_of_liesOver B P C Q.val
    haveI : J.LiesOver (IsLocalRing.maximalIdeal T) := liesOver_map_of_liesOver P T C Q.val
    exact ⟨J,Ideal.IsIntegral.isMaximal_of_isMaximal_comap (R := T) _ ((congrArg Ideal.IsMaximal (J.over_def (IsLocalRing.maximalIdeal T))).mp inferInstance)⟩
  invFun q := by
    haveI := (mem_primesOver_of_isPrime (Rₚ := T) (Sₚ := C) (Q := q.asIdeal)).2
    exact ⟨q.asIdeal.comap (algebraMap B C), Ideal.IsPrime.under B q.asIdeal,
      liesOver_comap_of_liesOver P T q.asIdeal⟩
  left_inv Q := by
    haveI : Q.val.IsMaximal := Ideal.IsIntegral.isMaximal_of_isMaximal_comap (R := A) _ ((congrArg Ideal.IsMaximal (Q.val.over_def P)).mp inferInstance)
    exact Subtype.ext (under_map_of_isMaximal B P C Q.val)
  right_inv q := MaximalSpectrum.ext (IsLocalization.map_under (Algebra.algebraMapSubmonoid B P.primeCompl) C q.asIdeal)

theorem primesOverToBranches_inertia (Q : P.primesOver B) :
    (IsLocalRing.maximalIdeal T).inertiaDeg ((primesOverToBranches P T C Q).asIdeal) = P.inertiaDeg Q.val := by
  haveI : Q.val.IsMaximal := Ideal.IsIntegral.isMaximal_of_isMaximal_comap (R := A) _ ((congrArg Ideal.IsMaximal (Q.val.over_def P)).mp inferInstance)
  haveI := liesOver_map_of_liesOver P T C Q.val
  exact inertiaDeg_map_eq_inertiaDeg P T C Q.val

end Localization

end
end ConjectureEGeometry.ChowFiniteOrder
