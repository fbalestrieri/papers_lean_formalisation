import ConjectureE.Gabber.BasicCuts
import ConjectureE.Gabber.PasteTwist

/-! # The ideal of principal opens admitting a twisted bundle -/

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
namespace Principal
variable {z : Representative (space R) n} {W : (space R).Opens}

variable {k : Type} [Field k] [Infinite k] (p : space R ⟶ space k) [LocallyOfFiniteType p]

include p in
theorem add (hn : 0 < n) {x y : R} (h : HasBundle z (basic x)) (h' : HasBundle z (basic y)) :
    HasBundle z (basic (x+y)) := by
  obtain ⟨F,m,hm,hF,hp⟩ := h.normalise p (affine x) hn
  obtain ⟨H,l,hl,hH,hq⟩ := h'.normalise p (affine y) hn
  have i : basic x ⊓ basic y ≤ basic x := inf_le_left
  have j : basic x ⊓ basic y ≤ basic y := inf_le_right
  obtain ⟨s,t,hs,_,he,⟨e⟩⟩ := Twisted.match_copies p (inter_affine x y) hn hm hl
    (hF.restrict i) (hH.restrict j) (F.power_basis_restrict n i hp)
    (H.power_basis_restrict n j hq)
  let D := cut z (basic (x+y)) x
  let E := cut z (basic (x+y)) y
  have hv : (H.copies t).Bundle (s*m) := by rw [he]; exact hH.copies t
  exact ⟨_,s*m,mul_pos hs hm,D.paste_bundle (F := F.copies s) (H := H.copies t)
    E e (cut_unit x y) (hF.copies s) hv⟩

include p in
theorem global_bundle [Nontrivial R] (hn : 0 < n)
    (h : ∀ t : space R, ∃ U : (space R).Opens, t ∈ U ∧ HasBundle z U) :
    HasBundle z ⊤ := by
  obtain ⟨u⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  obtain ⟨U,_,hU⟩ := h u
  let I : Ideal R :=
    { carrier := {x | HasBundle z (basic x)}
      zero_mem' := hU.restrict (by
        change PrimeSpectrum.basicOpen (0 : R) ≤ _
        rw [PrimeSpectrum.basicOpen_zero]; exact bot_le)
      add_mem' := fun hx hy => add p hn hx hy
      smul_mem' := fun r x hx => HasBundle.restrict hx (by
        rw [smul_eq_mul,mul]; exact inf_le_right) }
  have hi : I = ⊤ := by
    by_contra e
    obtain ⟨q,hq,hl⟩ := Ideal.exists_le_maximal I e
    let t : PrimeSpectrum R := ⟨q,hq.isPrime⟩
    obtain ⟨V,ht,hV⟩ := h t
    obtain ⟨_,⟨x,rfl⟩,hx,he⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show t ∈ (V.1 : Set (PrimeSpectrum R)) from ht) V.isOpen
    exact hx (hl (show x ∈ I from hV.restrict he))
  have ho : HasBundle z (basic 1) := show (1 : R) ∈ I by rw [hi]; trivial
  exact ho.restrict (by rw [basic,PrimeSpectrum.basicOpen_one])

end Principal

end Twist

end
end ConjectureE.Gabber
