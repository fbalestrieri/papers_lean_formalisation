import ConjectureE.Gabber.CoherentOnAffine

/-! # The locally free locus of a twisted module -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber
open SheafLift SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {Y W Z : Scheme.{0}} {n r : ℕ}
variable {R S T A B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
namespace Twist
variable {X : Scheme.{0}}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable {z : Representative X n} {W V : X.Opens} {a b c d : Point z W}

namespace Twisted
variable {F H J : Twisted z W r} {m : ℕ}

open Module OpenPair

/-- The locally free locus of a specified rank. -/
def good (F : Twisted z W r) (m : ℕ) : X.Opens :=
  ⨆ (U : X.Opens) (i : U ≤ W) (_ : (F.restrict i).Bundle m), U

theorem mem_good {x : X} : x ∈ F.good m ↔
    ∃ (U : X.Opens) (i : U ≤ W), (F.restrict i).Bundle m ∧ x ∈ U := by
  simp only [good,TopologicalSpace.Opens.mem_iSup,exists_prop]

theorem le_good (i : V ≤ W) (h : (F.restrict i).Bundle m) : V ≤ F.good m :=
  fun _ hx => mem_good.mpr ⟨V,i,h,hx⟩

theorem local_condition (a : Point z W) (ha : a.P.Inside (F.good m)) :
    ∃ t : Set a.R, Ideal.span t = ⊤ ∧ ∀ x ∈ t,
      Module.Finite (Left x) (F.obj (a.away x)) ∧ Projective (Left x) (F.obj (a.away x)) ∧
      ∀ p : PrimeSpectrum (Left x), rankAtStalk (F.obj (a.away x)) p = m := by
  refine ⟨{x | Module.Finite (Left x) (F.obj (a.away x)) ∧
    Projective (Left x) (F.obj (a.away x)) ∧
    ∀ p : PrimeSpectrum (Left x), rankAtStalk (F.obj (a.away x)) p = m},?_,fun _ h => h⟩
  by_contra e
  obtain ⟨q,hq,hl⟩ := Ideal.exists_le_maximal _ e
  let t : PrimeSpectrum a.R := ⟨q,hq.isPrime⟩
  obtain ⟨U,i,h,hu⟩ := mem_good.mp (ha t)
  obtain ⟨_,⟨y,rfl⟩,hy,he⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show t ∈ ((a.P.map ⁻¹ᵁ U).1 : Set (PrimeSpectrum a.R)) from hu) (a.P.map ⁻¹ᵁ U).isOpen
  have hh : (a.away y).P.Inside U := by
    intro s
    apply he
    change PrimeSpectrum.comap (algebraMap a.R (Left y)) s ∈ (PrimeSpectrum.basicOpen y : Set _)
    rw [← PrimeSpectrum.localization_away_comap_range (Left y)]
    exact ⟨s,rfl⟩
  let b := (a.away y).move hh
  exact hy (hl (Ideal.subset_span (show Module.Finite (Left y) (F.obj (a.away y)) ∧
    Projective (Left y) (F.obj (a.away y)) ∧
    ∀ p : PrimeSpectrum (Left y), rankAtStalk (F.obj (a.away y)) p = m from
    ⟨h.finite b,h.proj b,h.rank b⟩)))

theorem at_good (a : Point z W) (ha : a.P.Inside (F.good m)) :
    Module.Finite a.R (F.obj a) ∧ Projective a.R (F.obj a) ∧
    ∀ p : PrimeSpectrum a.R, rankAtStalk (F.obj a) p = m := by
  obtain ⟨t,ht,he⟩ := local_condition a ha
  haveI : Module.FinitePresentation a.R (F.obj a) := by
    apply Module.FinitePresentation.of_localizationSpan _ ht
    rintro ⟨r,hr⟩
    obtain ⟨hf,hp,_⟩ := he r hr
    haveI := Module.finitePresentation_of_projective (Left r) (F.obj (a.away r))
    exact Cartesian.finite_at r (F.cart (Arrow.toAway a r))
  haveI : Module.Flat a.R (F.obj a) := by
    apply Module.flat_of_localized_span _ _ _ ht
    rintro ⟨r,hr⟩
    obtain ⟨_,hp,_⟩ := he r hr
    exact Cartesian.flat_at r (F.cart (Arrow.toAway a r))
  refine ⟨inferInstance,Module.Flat.projective_of_finitePresentation,fun p => ?_⟩
  obtain ⟨r,hr,hn⟩ : ∃ r ∈ t, r ∉ p.asIdeal := by
    by_contra! h
    exact p.isPrime.ne_top (top_unique (ht ▸ (Ideal.span_le.mpr h : Ideal.span t ≤ p.asIdeal)))
  obtain ⟨q,rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap a.R (Left r))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Left r) r]
    exact hn
  exact ((F.cart (Arrow.toAway a r)).rank q).symm.trans ((he r hr).2.2 q)

theorem bundle_of_le_good (i : V ≤ W) (h : V ≤ F.good m) : (F.restrict i).Bundle m := by
  have hv (a : Point z V) := at_good (F := F) (m := m) (a.grow i) (fun t => h (a.inside t))
  exact ⟨fun a => (hv a).1,fun a => (hv a).2.1,fun a => (hv a).2.2⟩

theorem bundle_of_good (h : W ≤ F.good m) : F.Bundle m :=
  bundle_of_le_good le_rfl h

end Twisted

end Twist

end
end ConjectureE.Gabber
