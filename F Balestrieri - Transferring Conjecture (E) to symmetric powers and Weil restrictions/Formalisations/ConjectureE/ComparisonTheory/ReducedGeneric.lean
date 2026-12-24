import ConjectureE.ComparisonTheory.GenericAlgebraic

/-! # A reduced finite scheme over a characteristic-zero domain is generically étale -/

namespace ConjectureE.ComparisonTheory.Curves
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

open Polynomial
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

open scoped nonZeroDivisors TensorProduct
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

attribute [local instance] IsArtinianRing.fieldOfSubtypeIsMaximal

theorem reduced_etale (K A : Type) [Field K] [CharZero K] [CommRing A] [Algebra K A]
    [Module.Finite K A] [IsReduced A] : Algebra.FormallyEtale K A := by
  haveI : IsArtinianRing A := isArtinian_of_tower K inferInstance
  rw [Algebra.FormallyEtale.iff_of_equiv ((IsArtinianRing.equivPi A).restrictScalars K),
    Algebra.FormallyEtale.pi_iff]
  exact fun _ => Algebra.FormallyEtale.of_isSeparable K _

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem finite_open (R A : Type) [CommRing R] [IsDomain R] [CharZero R] [IsNoetherianRing R]
    [CommRing A] [IsReduced A] [Algebra R A] [Module.Finite R A] :
    ∃ r : R, r ≠ 0 ∧ Algebra.Etale R (Localization.Away (algebraMap R A r)) := by
  let K := FractionRing R
  let B := K ⊗[R] A
  haveI : IsReduced B :=
    isReduced_localizationPreserves (Algebra.algebraMapSubmonoid A R⁰) B inferInstance
  haveI := reduced_etale K B
  haveI : Algebra.FormallyEtale R K := Algebra.FormallyEtale.of_isLocalization R⁰
  haveI := Algebra.FormallyEtale.comp R K B
  haveI : IsLocalization (Algebra.algebraMapSubmonoid A (⊥ : Ideal R).primeCompl) B := by
    rw [Ideal.primeCompl_bot]
    infer_instance
  exact GeometricCohomology.Ramification.spread_etale (A := A) (B := B) (⊥ : Ideal R)

theorem polynomial_quotient [IsDomain R] (I : Ideal R[X]) {P : R[X]} (hp : P ≠ 0)
    (h : P ∈ I) : Algebra.IsAlgebraic R (R[X] ⧸ I) := by
  let f := Ideal.Quotient.mkₐ R I
  have he : IsAlgebraic R (f X) := by
    refine ⟨P,hp,?_⟩
    rw [aeval_algHom_apply,aeval_X_left]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h
  constructor
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective R I x
  change IsAlgebraic R (f p)
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,show f (Polynomial.C a) =
      algebraMap R _ a from f.commutes a]
    exact (isIntegral_algebraMap (x := a)).isAlgebraic.mul (he.pow _)

end
end ConjectureE.ComparisonTheory.Curves
