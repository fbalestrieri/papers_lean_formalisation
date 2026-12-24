import ConjectureE.Projection.ProjectionEquations
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.UniqueFactorizationDomain.Kaplansky

/-! # Principal equations in height one -/

open IsLocalRing
namespace ConjectureE.Projection
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {R A : Type} [CommRing R] [CommRing A]

theorem factorial_of_principal [IsDomain R] [IsNoetherianRing R]
    (h : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → P.height ≤ 1 → P.IsPrincipal) :
    UniqueFactorizationMonoid R := by
  apply UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime.mpr
  intro I hn hi
  obtain ⟨x,hx,hx0⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hn)
  have he : x ≠ 0 := hx0
  obtain ⟨P,hP,hPI⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {x})
    (I.span_singleton_le_iff_mem.mpr hx)
  have ht := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hP
  have hp : P ≠ ⊥ := by
    intro e
    exact hx0 (e ▸ hP.1.2 (Ideal.mem_span_singleton_self x))
  obtain ⟨y,hy⟩ := (h P hP.1.1 hp ht).principal
  change P = Ideal.span {y} at hy
  have hy0 : y ≠ 0 := fun e => hp (hy.trans (Ideal.span_singleton_eq_bot.mpr e))
  refine ⟨y,hPI (hy.symm ▸ Ideal.mem_span_singleton_self y),
    (Ideal.span_singleton_prime hy0).mp ?_⟩
  rw [← hy]
  exact hP.1.1

theorem principal_under [IsDomain R] [IsDomain A] [UniqueFactorizationMonoid R]
    [Algebra R A] [Module.Flat R A]
    (P : Ideal A) [P.IsPrime] (hp : P.height ≤ 1) :
    (P.under R).IsPrincipal := by
  by_cases hn : P.under R = ⊥
  · rw [hn]; infer_instance
  obtain ⟨x,hx,hpr⟩ := (show (P.under R).IsPrime from inferInstance).exists_mem_prime_of_ne_bot hn
  let Q : Ideal R := Ideal.span {x}
  haveI : Q.IsPrime := (Ideal.span_singleton_prime hpr.ne_zero).mpr hpr
  have he : Q = P.under R := by
    by_contra hn
    obtain ⟨J,hJ,hj,hq⟩ := Ideal.exists_ideal_lt_liesOver_of_lt P
      (show Q < P.under R from lt_of_le_of_ne ((P.under R).span_singleton_le_iff_mem.mpr hx) hn)
    have hne : J ≠ ⊥ := by
      intro e
      have h : x ∈ J.under R := hq.over ▸ (show x ∈ Q from Ideal.mem_span_singleton_self _)
      rw [e] at h
      exact hpr.ne_zero ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R A)).mp h)
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hne)
    rw [Ideal.height_bot,zero_add] at h1
    have H := (add_le_add_left h1 1).trans
      ((Ideal.height_add_one_le_of_lt_of_isPrime hJ).trans hp)
    exact (by decide : ¬ (1 : ℕ∞) + 1 ≤ 1) H
  rw [← he]
  exact (inferInstance : (Ideal.span {x}).IsPrincipal)

theorem nonzero_under_localization [Algebra R A] (T : Submonoid R) [IsLocalization T A]
    {P : Ideal A} (h : P ≠ ⊥) : P.under R ≠ ⊥ := by
  intro e
  apply h
  rw [← IsLocalization.map_under T A P,e,Ideal.map_bot]

theorem factorial_localization [IsDomain R] [UniqueFactorizationMonoid R]
    [IsDomain A] [Algebra R A] (T : Submonoid R) [IsLocalization T A] :
    UniqueFactorizationMonoid A := by
  haveI := IsLocalization.flat A T
  apply UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime.mpr
  intro P hn hp
  have h := nonzero_under_localization T hn
  obtain ⟨x,hx,hx'⟩ := (show (P.under R).IsPrime from inferInstance).exists_mem_prime_of_ne_bot h
  refine ⟨algebraMap R A x,hx,(Ideal.span_singleton_prime
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R A)).mpr hx'.ne_zero)).mp ?_⟩
  rw [← Set.image_singleton,← Ideal.map_span]
  exact IsLocalization.isPrime_of_isPrime_disjoint T A _
    ((Ideal.span_singleton_prime hx'.ne_zero).mpr hx')
    (((IsLocalization.disjoint_under_iff T A P).mpr hp.ne_top).mono_right
      ((P.under R).span_singleton_le_iff_mem.mpr hx))

variable {k : Type} [Field k] [Algebra k R] [Algebra k A]

theorem Distinguished.principal [IsDomain R] [IsNoetherianRing R]
    [UniqueFactorizationMonoid R] [IsDomain A] [Algebra.FiniteType k A]
    {m : Ideal A} [m.IsMaximal] (P : Ideal (Localization.AtPrime m)) [P.IsPrime]
    (hp : P.height ≤ 1) {f : R →ₐ[k] A} (h : Distinguished (P.under A) m f)
    (he : ((algebraMap A (Localization.AtPrime m)).comp f.toRingHom).FormallyEtale) :
    P.IsPrincipal := by
  let L := Localization.AtPrime m
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  haveI := Algebra.FiniteType.of_restrictScalars_finiteType k R A
  haveI : Algebra.FinitePresentation R A := Algebra.FinitePresentation.of_finiteType.mp
    inferInstance
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : Algebra.IsEtaleAt R m := by
    apply RingHom.formallyEtale_algebraMap.mp
    rw [IsScalarTower.algebraMap_eq R A (Localization.AtPrime m)]
    exact he
  haveI := flat_of_etale_at R m
  have hi : P.under A ≤ m :=
    (Ideal.comap_mono (le_maximalIdeal (Ideal.IsPrime.ne_top ‹P.IsPrime›))).trans
      Localization.AtPrime.under_maximalIdeal.le
  have eq := h.equations hi he
  rw [IsLocalization.map_under m.primeCompl] at eq
  rw [eq]
  apply Submodule.IsPrincipal.map_ringHom
  change ((P.under A).under R).IsPrincipal
  rw [Ideal.under_under]
  exact principal_under P hp

end
end ConjectureE.Projection
