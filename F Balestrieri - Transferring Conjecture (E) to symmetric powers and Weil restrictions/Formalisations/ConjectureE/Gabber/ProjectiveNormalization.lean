import ConjectureE.Gabber.LocalCoordinatesOfMaps

/-! # Normalisation and choice of coordinates -/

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

namespace Param
open ProjectiveSpace AuxiliaryProduct
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme.{0}} {k : Type} [Field k] {m d : ℕ}

variable {c c' : k →+* R} {v w : Fin (m+1) → R} {q p : space R ⟶ P k m}

theorem normal_exists [IsLocalRing R] (q : space R ⟶ P k m) :
    ∃ (c : k →+* R) (v : Fin (m+1) → R), Normal c v q := by
  obtain ⟨C,hC⟩ := coordinate_cover q
  obtain ⟨t,u,hu⟩ := local_lift (𝟙 (space R)) C.openCover
  obtain ⟨d,w,i,hi,he⟩ := hC t
  refine ⟨(Spec.preimage u).hom.comp d,(Spec.preimage u).hom ∘ w,i,by simp [hi],?_⟩
  rw [← affinePoint_natural_morphism d w i hi u,← he,← Category.assoc]
  change u ≫ C.f t = 𝟙 _ at hu
  rw [hu,Category.id_comp]

theorem normal_over [IsLocalRing R] (h : q ≫ projectiveStructure k m = spec c) :
    ∃ v, Normal c v q := by
  obtain ⟨d,v,hv⟩ := normal_exists q
  have he : d = c := congrArg CommRingCat.Hom.hom (Spec.map_injective (hv.over.symm.trans h))
  subst d
  exact ⟨v,hv⟩

theorem shows_exists (c : k →+* R) (i : Fin (m+1)) (h : IsUnit (v i)) :
    ∃ q, Shows c v q := by
  let w := fun j => (h.unit⁻¹).val * v j
  have e : w i = 1 := h.unit.inv_mul
  exact ⟨affinePoint c w i e,h.unit⁻¹,i,e,rfl⟩

theorem Shows.pull (h : Shows c v q) (u : space S ⟶ space R) :
    Shows ((Spec.preimage u).hom.comp c) ((Spec.preimage u).hom ∘ v) (u ≫ q) := by
  have he := h.change (Spec.preimage u).hom
  rwa [show spec (Spec.preimage u).hom = u from Spec.map_preimage _] at he

theorem spec_inj {f g : R →+* S} (e : spec f = spec g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective e)

end Param

end
end ConjectureE.Gabber
