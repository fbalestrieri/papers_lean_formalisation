import ConjectureE.Gabber.TwistedCandidates
import ConjectureE.Gabber.SemilocalSelection

/-! # Principal neighbourhoods of a finite set on an affine chart -/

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

open OpenPair
namespace Window
variable (U : Window W)

def basic (x : U.R) : X.Opens := U.P.map ''ᵁ PrimeSpectrum.basicOpen x

theorem mem_basic (x : U.R) (q : PrimeSpectrum U.R) :
    U.P.map q ∈ U.basic x ↔ x ∉ q.asIdeal := by
  constructor
  · rintro ⟨t,ht,he⟩
    rwa [← U.P.map.injective he]
  · exact fun h => ⟨q,h,rfl⟩

abbrev support (T : Set X) : Set (PrimeSpectrum U.R) := U.P.map ⁻¹' T

theorem support_finite {T : Set X} (h : T.Finite) : (U.support T).Finite :=
  h.preimage U.P.map.injective.injOn

theorem subset_basic {T : Set X} (h : T ⊆ W) {x : U.R}
    (hx : x ∈ Selected.away (U.support T)) : T ⊆ U.basic x := by
  intro t ht
  have he : t ∈ Set.range U.P.map := by rw [U.range_eq]; exact h ht
  obtain ⟨q,rfl⟩ := he
  exact (U.mem_basic x q).mpr (hx q ht)

theorem shrink {T : Set X} (h : T.Finite) (hv : T ⊆ V) :
    ∃ x ∈ Selected.away (U.support T), U.basic x ≤ V := by
  obtain ⟨x,hx,he⟩ := Selected.shrink (U.support_finite h)
    (U := U.P.map ⁻¹ᵁ V) (fun _ ht => hv ht)
  refine ⟨x,hx,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact he ht

theorem in_basic (x : U.R) : (U.P.refine (Left x)).Inside (U.basic x) := by
  intro t
  refine ⟨spec (algebraMap U.R (Left x)) t,?_,rfl⟩
  change PrimeSpectrum.comap (algebraMap U.R (Left x)) t ∈ (PrimeSpectrum.basicOpen x : Set _)
  rw [← PrimeSpectrum.localization_away_comap_range (Left x) x]
  exact ⟨t,rfl⟩

theorem unit_of_inside {P : Probe X} (f : U.P.Map P) {x : U.R}
    (h : P.Inside (U.basic x)) : IsUnit (f.hom x) := by
  rw [← Ideal.span_singleton_eq_top]
  by_contra hn
  obtain ⟨q,hq,hl⟩ := Ideal.exists_le_maximal _ hn
  let t : PrimeSpectrum P.R := ⟨q,hq.isPrime⟩
  have he := h t
  rw [← f.comm,Scheme.Hom.comp_apply] at he
  exact (U.mem_basic x _).mp he (hl (Ideal.subset_span (Set.mem_singleton _)))

end Window

end Twist

end
end ConjectureE.Gabber
