import ConjectureE.Gabber.CartesianEquivalences
import Mathlib.RingTheory.LocalProperties.FinitePresentation

/-! # Detection of cartesian maps and finite projectivity on two principal opens -/

namespace ConjectureE.Gabber
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open scoped TensorProduct
open Module
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {M N P Q : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [AddCommGroup P]

theorem span_pair {x y : R} (h : IsUnit (x+y)) : Ideal.span ({x,y} : Set R) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.add_mem _ (Ideal.subset_span (by simp))
    (Ideal.subset_span (by simp))) h

namespace Cartesian

theorem finite_at (x : R) [Module (Localization.Away x) N] [Module.FinitePresentation (Localization.Away x) N]
    {f : M → N} (h : Cartesian (algebraMap R (Localization.Away x)) f) :
    Module.FinitePresentation (Localization.Away x) (LocalizedModule.Away x M) := by
  have hc := of_base (IsLocalizedModule.isBaseChange (Submonoid.powers x) (Localization.Away x)
    (LocalizedModule.mkLinearMap (Submonoid.powers x) M))
  exact Module.FinitePresentation.of_equiv (h.transport hc (.refl R M))

theorem flat_at (x : R) [Module (Localization.Away x) N] [Flat (Localization.Away x) N]
    {f : M → N} (h : Cartesian (algebraMap R (Localization.Away x)) f) :
    Flat R (LocalizedModule.Away x M) := by
  apply (flat_iff_of_isLocalization (Localization.Away x) (Submonoid.powers x) _).mp
  have hc := of_base (IsLocalizedModule.isBaseChange (Submonoid.powers x) (Localization.Away x)
    (LocalizedModule.mkLinearMap (Submonoid.powers x) M))
  exact Flat.of_linearEquiv (hc.transport h (.refl R M))

theorem proj_pair {x y : R} (h : IsUnit (x+y)) [Module (Localization.Away x) N]
    [Module (Localization.Away y) P] [Module.Finite (Localization.Away x) N]
    [Module.Finite (Localization.Away y) P] [Projective (Localization.Away x) N]
    [Projective (Localization.Away y) P] {f : M → N} {g : M → P}
    (hf : Cartesian (algebraMap R (Localization.Away x)) f)
    (hg : Cartesian (algebraMap R (Localization.Away y)) g) :
    Module.Finite R M ∧ Projective R M := by
  haveI := Module.finitePresentation_of_projective (Localization.Away x) N
  haveI := Module.finitePresentation_of_projective (Localization.Away y) P
  haveI : Module.FinitePresentation R M := by
    apply Module.FinitePresentation.of_localizationSpan _ (span_pair h)
    rintro ⟨r,hr⟩
    rcases (show r = x ∨ r = y by simpa using hr) with rfl|rfl
    · exact finite_at _ hf
    · exact finite_at _ hg
  haveI : Flat R M := by
    apply Module.flat_of_localized_span _ _ _ (span_pair h)
    rintro ⟨r,hr⟩
    rcases (show r = x ∨ r = y by simpa using hr) with rfl|rfl
    · exact flat_at _ hf
    · exact flat_at _ hg
  exact ⟨inferInstance,Flat.projective_of_finitePresentation⟩

theorem rank_pair {x y : R} (h : IsUnit (x+y)) [Module (Localization.Away x) N]
    [Module (Localization.Away y) P] [Module.Finite R M] [Flat R M]
    {f : M → N} {g : M → P} (hf : Cartesian (algebraMap R (Localization.Away x)) f)
    (hg : Cartesian (algebraMap R (Localization.Away y)) g) {d : ℕ}
    (hn : ∀ p : PrimeSpectrum (Localization.Away x), rankAtStalk N p = d)
    (hp : ∀ p : PrimeSpectrum (Localization.Away y), rankAtStalk P p = d)
    (p : PrimeSpectrum R) : rankAtStalk M p = d := by
  by_cases hx : x ∈ p.asIdeal
  · have hy : y ∉ p.asIdeal := fun hy =>
      p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem (p.asIdeal.add_mem hx hy) h)
    obtain ⟨q,rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away y))) :=
      by rw [PrimeSpectrum.localization_away_comap_range _ y]; exact hy
    exact (hg.rank q).symm.trans (hp q)
  · obtain ⟨q,rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away x))) :=
      by rw [PrimeSpectrum.localization_away_comap_range _ x]; exact hx
    exact (hf.rank q).symm.trans (hn q)

end Cartesian

end
end ConjectureE.Gabber
