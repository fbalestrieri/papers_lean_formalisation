import ConjectureE.SheafLift.BrauerTests

/-! # Spreading finite étaleness away from a chosen prime -/

open scoped nonZeroDivisors
namespace ConjectureE.GeometricCohomology.Ramification
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 820000
set_option maxRecDepth 3500

variable {k K F L E M : Type} [Field k] [Field K] [Field F] [Field L] [Field E] [Field M]
    {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

open NormalOpen

variable [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]

theorem etale_at_of_localization (M : Submonoid A) [IsLocalization M B]
    [Algebra.FormallyEtale R B] (q : Ideal A) [q.IsPrime] (h : M ≤ q.primeCompl) :
    Algebra.IsEtaleAt R q := by
  let L := Localization.AtPrime q
  letI := IsLocalization.localizationAlgebraOfSubmonoidLe B L _ _ h
  haveI := IsLocalization.localization_isScalarTower_of_submonoid_le B L _ _ h
  haveI := IsLocalization.isLocalization_of_submonoid_le B L _ _ h
  haveI : IsScalarTower R B L := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply R A L,IsScalarTower.algebraMap_apply R A B,
      IsScalarTower.algebraMap_apply A B L]
  haveI : Algebra.FormallyEtale B L :=
    Algebra.FormallyEtale.of_isLocalization (q.primeCompl.map (algebraMap A B))
  exact Algebra.FormallyEtale.comp R B L

theorem spread_etale [IsNoetherianRing R] [Module.Finite R A]
    (p : Ideal R) [p.IsPrime] [IsLocalization (Algebra.algebraMapSubmonoid A p.primeCompl) B]
    [Algebra.FormallyEtale R B] :
    ∃ r ∉ p, Algebra.Etale R (Localization.Away (algebraMap R A r)) := by
  haveI : Algebra.FinitePresentation R A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let f := algebraMap R A
  let T := (PrimeSpectrum.comap f) '' (Algebra.etaleLocus R A)ᶜ
  have hc : IsClosed T :=
    PrimeSpectrum.isClosedMap_comap_of_isIntegral f (algebraMap_isIntegral_iff.mpr inferInstance)
      _ Algebra.isOpen_etaleLocus.isClosed_compl
  have he : (⟨p,inferInstance⟩ : PrimeSpectrum R) ∈ Tᶜ := by
    rintro ⟨q,hq,e⟩
    apply hq
    apply etale_at_of_localization (B := B) (Algebra.algebraMapSubmonoid A p.primeCompl)
    rintro _ ⟨x,hx,rfl⟩
    change x ∉ (PrimeSpectrum.comap f q).asIdeal
    rwa [e]
  obtain ⟨_,⟨_,⟨r,rfl⟩,rfl⟩,hr,h⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open he hc.isOpen_compl
  refine ⟨r,hr,Algebra.basicOpen_subset_etaleLocus_iff_etale.mp ?_⟩
  intro q hq
  by_contra hn
  exact h (show PrimeSpectrum.comap f q ∈ PrimeSpectrum.basicOpen r from hq) ⟨q,hn,rfl⟩

end
end ConjectureE.GeometricCohomology.Ramification
