import ConjectureE.Gabber.AffineSummand

/-! # Local detection of equality and invertibility on probes -/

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

open OpenPair

theorem span_neighbourhoods (a : Point z W) (p : Point z W → Prop)
    (h : ∀ t : space a.R, ∃ U : X.Opens, a.P.map t ∈ U ∧
      ∀ b : Point z W, b.P.Inside U → p b) :
    Ideal.span {x | p (a.away x)} = ⊤ := by
  by_contra e
  obtain ⟨q,hq,hl⟩ := Ideal.exists_le_maximal _ e
  let t : PrimeSpectrum a.R := ⟨q,hq.isPrime⟩
  obtain ⟨U,hu,hp⟩ := h t
  obtain ⟨_,⟨y,rfl⟩,hy,he⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show t ∈ ((a.P.map ⁻¹ᵁ U).1 : Set (PrimeSpectrum a.R)) from hu) (a.P.map ⁻¹ᵁ U).isOpen
  apply hy
  apply hl
  apply Ideal.subset_span
  apply hp
  intro s
  apply he
  change PrimeSpectrum.comap (algebraMap a.R (Left y)) s ∈ (PrimeSpectrum.basicOpen y : Set _)
  rw [← PrimeSpectrum.localization_away_comap_range (Left y) y]
  exact ⟨s,rfl⟩

theorem Hom.bijective_of_local (f : F.Hom H) (a : Point z W)
    (h : ∀ t : space a.R, ∃ U : X.Opens, a.P.map t ∈ U ∧
      ∀ b : Point z W, b.P.Inside U → Function.Bijective (f.app b)) :
    Function.Bijective (f.app a) := by
  apply bijective_of_localized_span _ (span_neighbourhoods a (fun b => Function.Bijective (f.app b)) h)
  rintro ⟨x,hx⟩
  let g := Arrow.toAway a x
  let e := LinearEquiv.ofBijective (f.app (a.away x)) hx
  have he : Cartesian (RingHom.id (a.away x).R) (f.app (a.away x)) := Cartesian.of_equiv e
  apply Cartesian.local_bijective (S := Left x) x (H.cart g) (f.app a)
  have hc : H.map g ∘ f.app a = f.app (a.away x) ∘ F.map g := funext (f.natural g)
  rw [hc]
  exact he.comp (F.cart g)

theorem Hom.zero_of_local (f : F.Hom H) (a : Point z W)
    (h : ∀ t : space a.R, ∃ U : X.Opens, a.P.map t ∈ U ∧
      ∀ b : Point z W, b.P.Inside U → ∀ y, f.app b y = 0)
    (y : F.obj a) : f.app a y = 0 := by
  let I := (a.R ∙ (f.app a y)).annihilator
  suffices hi : Ideal.span {x | ∀ w, f.app (a.away x) w = 0} ≤ I.radical by
    rw [span_neighbourhoods a (fun b => ∀ w, f.app b w = 0) h] at hi
    have e : (1 : a.R) ∈ I.radical := hi (Submodule.mem_top)
    obtain ⟨n,hn⟩ := e
    simpa using (Submodule.mem_annihilator.mp hn) (f.app a y) (Submodule.mem_span_singleton_self _)
  apply Ideal.span_le.mpr
  intro x hx
  let g := Arrow.toAway a x
  have he : H.map g (f.app a y) = H.map g 0 := by
    rw [f.natural,(H.cart g).lin.zero]
    exact hx _
  obtain ⟨n,hn⟩ := Cartesian.clear_eq (S := Left x) x (H.cart g) he
  rw [smul_zero] at hn
  refine ⟨n,?_⟩
  apply Submodule.mem_annihilator.mpr
  intro z hz
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hz
  rw [smul_comm,hn,smul_zero]

end Twisted

end Twist

end
end ConjectureE.Gabber
