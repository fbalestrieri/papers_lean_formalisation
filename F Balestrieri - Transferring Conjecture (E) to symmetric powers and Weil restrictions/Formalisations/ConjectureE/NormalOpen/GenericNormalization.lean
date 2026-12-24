import ConjectureE.NormalOpen.NormalOpen
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Locus

/-! # Étale charts in a finite separable extension -/

open scoped nonZeroDivisors
namespace ConjectureE.NormalOpen
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {R : Type} [CommRing R] [IsDomain R] (F L : Type)
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field L] [Algebra R L] [Algebra F L] [IsScalarTower R F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]

omit [IsDomain R] [FiniteDimensional F L] [Algebra.IsSeparable F L] in
include F in
theorem faithful : FaithfulSMul R L := by
  apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
  rw [IsScalarTower.algebraMap_eq R F L]
  exact (algebraMap F L).injective.comp (IsFractionRing.injective R F)

omit [Algebra.IsSeparable F L] in
include F in
theorem algebraic : Algebra.IsAlgebraic R L :=
  ⟨fun _ => (IsFractionRing.isAlgebraic_iff R F L).mpr (Algebra.IsAlgebraic.isAlgebraic _)⟩

omit [IsDomain R] [FiniteDimensional F L] in
include F L in
theorem generically_etale {B : Type} [CommRing B] [IsDomain B] [Algebra R B]
    [Algebra B L] [IsScalarTower R B L] [IsFractionRing B L] [Algebra.FinitePresentation R B] :
    ∃ b : B, b ≠ 0 ∧ Algebra.Etale R (Localization.Away b) := by
  let T := Localization.AtPrime (⊥ : Ideal B)
  haveI : IsFractionRing B T := by
    change IsLocalization B⁰ T
    rw [← Ideal.primeCompl_bot]
    infer_instance
  haveI : Algebra.FormallyEtale R F := Algebra.FormallyEtale.of_isLocalization R⁰
  haveI := Algebra.FormallyEtale.of_isSeparable F L
  haveI := Algebra.FormallyEtale.comp R F L
  haveI : Algebra.IsEtaleAt R (⊥ : Ideal B) :=
    Algebra.FormallyEtale.of_equiv
      (IsFractionRing.algEquivOfAlgEquiv (K := L) (L := T) (AlgEquiv.refl : B ≃ₐ[R] B))
  exact Algebra.exists_etale_of_isEtaleAt (⊥ : Ideal B)

omit [IsDomain R] in
theorem etale_dvd {B : Type} [CommRing B] [Algebra R B] [Algebra.FinitePresentation R B]
    {x y : B} (h : x ∣ y) (hx : Algebra.Etale R (Localization.Away x)) :
    Algebra.Etale R (Localization.Away y) := by
  apply Algebra.basicOpen_subset_etaleLocus_iff_etale.mp
  apply Set.Subset.trans _ (Algebra.basicOpen_subset_etaleLocus_iff_etale.mpr hx)
  exact fun p hp h' => hp (p.asIdeal.mem_of_dvd h h')

attribute [local instance] baseAlgebra chartScalars

variable [IsIntegrallyClosed R] [IsNoetherianRing R]

include F in
theorem prepare (s : Set L) (hs : s.Finite) :
    ∃ a : R, a ≠ 0 ∧ ∀ r : R, r ≠ 0 → a ∣ r →
      Algebra.Etale R (chart L r) ∧ s ⊆ chart L r := by
  let B := integralClosure R L
  haveI := faithful (R := R) F L
  haveI := algebraic (R := R) F L
  haveI : Module.Finite R B := IsIntegralClosure.finite R F L B
  haveI : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension F L
  haveI : Algebra.FinitePresentation R B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨x,hx,he⟩ := generically_etale (R := R) (B := B) F L
  obtain ⟨d,hd,hdiv⟩ := (Algebra.IsIntegral.isIntegral (R := R) x).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hx)
  obtain ⟨b,hb,hb'⟩ := enough (R := R) L s hs
  refine ⟨d*b,mul_ne_zero hd hb,fun r hr h => ⟨?_,hb'.trans (mem_mono L b
    ((dvd_mul_left b d).trans h))⟩⟩
  haveI := away L r hr
  haveI : Algebra.Etale R (Localization.Away (algebraMap R B r)) :=
    etale_dvd (hdiv.trans (map_dvd _ ((dvd_mul_right d b).trans h))) he
  exact Algebra.Etale.of_equiv
    ((IsLocalization.algEquiv (.powers (algebraMap R B r)) (Localization.Away (algebraMap R B r)) (chart L r)).restrictScalars R)

end
end ConjectureE.NormalOpen
