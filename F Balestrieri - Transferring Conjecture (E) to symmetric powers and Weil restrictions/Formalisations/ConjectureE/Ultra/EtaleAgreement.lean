import ConjectureE.Ultra.HenselianObstruction
import ConjectureE.Hensel.CoefficientField

/-! # Separating the residue and infinitesimal parts of the degree comparison -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
namespace ConjectureE.Ultra
open Infinitesimal SheafLift ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ space k} [IsProper p] {l : ℕ}

/-- An étale neighbourhood of each diagonal point on which the two point
classes take identical character values over every extension. -/
def EtaleAgreement (p : X ⟶ space k) [IsProper p] (n : ℕ) :=
  ∀ (F : Type) [Field F] [CharZero F] (x : space F ⟶ X),
    ∃ (T : Scheme.{0}) (v : T ⟶ pullback p p), Etale v ∧
      Agreement p n (v ≫ pullback.fst p p) (v ≫ pullback.snd p p) ∧
      ∃ w : space F ⟶ T, w ≫ v = pullback.lift x x rfl

def ResidueAgreement (p : X ⟶ space k) [IsProper p] (n : ℕ) :=
  ∀ (F : Type) [Field F] [CharZero F], PseudoFinite F →
    ∀ x y : space F ⟶ X, x ≫ p = y ≫ p → Linked p n x y

variable {R F : Type} [CommRing R] [HenselianLocalRing R] [Field F] [CharZero F]
    (π : R →+* F) (hp : Function.Surjective π)
    {x y : space R ⟶ X} (h : x ≫ p = y ≫ p)

include hp h in
theorem EtaleAgreement.equal_reduction (A : EtaleAgreement p l)
    (e : spec π ≫ x = spec π ≫ y) : Linked p l x y := by
  obtain ⟨T,v,hv,ha,w,hw⟩ := A F (spec π ≫ x)
  let z := pullback.lift x y h
  have he : w ≫ v = spec π ≫ z := by
    rw [hw]
    apply pullback.hom_ext <;>
      simp only [z,pullback.lift_fst,pullback.lift_snd,Category.assoc,e]
  obtain ⟨t,ht,_⟩ := Hensel.lift π hp v z w he
  refine ⟨T,_,_,inferInstance,?_,ha,t,?_,?_⟩
  · simp only [Category.assoc,pullback.condition]
  · rw [← Category.assoc,ht]
    exact pullback.lift_fst ..
  rw [← Category.assoc,ht]
  exact pullback.lift_snd ..

include hp h in
theorem EtaleAgreement.lift_linked (A : EtaleAgreement p l)
    (he : Linked p l (spec π ≫ x) (spec π ≫ y)) : Linked p l x y := by
  let b := (Spec.preimage (x ≫ p)).hom
  have eb : spec b = x ≫ p := Spec.map_preimage _
  obtain ⟨j,hj,hb⟩ := Hensel.coefficient_field π hp b
  have ex : (spec j ≫ spec π ≫ x) ≫ p = x ≫ p := by
    rw [Category.assoc,Category.assoc,← eb,spec_comp,spec_comp,hb]
  have ey : (spec j ≫ spec π ≫ y) ≫ p = y ≫ p := by
    rw [Category.assoc,Category.assoc,← h,← eb,spec_comp,spec_comp,hb]
  have eq (z : space R ⟶ X) : spec π ≫ spec j ≫ spec π ≫ z = spec π ≫ z := by
    rw [← Category.assoc,spec_comp,hj,show spec (RingHom.id F) = 𝟙 _ from Spec.map_id _,
      Category.id_comp]
  exact (A.equal_reduction π hp ex (eq x)).symm.trans
    ((he.pull (spec j)).trans (A.equal_reduction π hp ey (eq y)))

include hp h in
theorem EtaleAgreement.henselian (A : EtaleAgreement p l)
    (B : ResidueAgreement p l) (P : PseudoFinite F) : Linked p l x y :=
  A.lift_linked π hp h (B F P _ _ (by rw [Category.assoc,h,Category.assoc]))

end
end ConjectureE.Ultra
