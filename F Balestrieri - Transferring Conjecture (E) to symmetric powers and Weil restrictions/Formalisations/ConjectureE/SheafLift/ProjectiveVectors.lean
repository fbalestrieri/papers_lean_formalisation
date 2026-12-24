import ConjectureE.SheafLift.CoordinateUnit

/-! # Normalised coordinates of maps into projective charts -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Projective
open ProjectiveSpace ConjectureEGeometry.AuxiliaryProduct
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {U V W : X.Etale}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {d : ℕ}

open KummerChart (coord coord_spec coord_nat)
variable {A B : CommRingCat.{0}} {i j : Fin (d+1)}

abbrev evalAt (p : Spec A ⟶ X) : Γ(X,⊤) →+* A :=
  (p.appTop ≫ (Scheme.ΓSpecIso A).hom).hom

theorem eval_coord (p : Spec A ⟶ X) (f : X ⟶ Spec B) (a : B) :
    evalAt p ((coord f).hom a) = (Spec.preimage (p ≫ f)).hom a := by
  change (coord f ≫ p.appTop ≫ (Scheme.ΓSpecIso A).hom).hom a = _
  rw [← Category.assoc,← coord_spec,← Spec.map_preimage (p ≫ f)]
  generalize Spec.preimage (p ≫ f) = l
  rw [Spec.preimage_map,coord,Category.assoc,Scheme.ΓSpecIso_naturality,
    Iso.inv_hom_id_assoc]

theorem eval_ext {u v : Γ(X,⊤)}
    (h : ∀ (A : CommRingCat.{0}) (p : Spec A ⟶ X), evalAt p u = evalAt p v) :
    u = v := by
  apply TopCat.Presheaf.section_ext X.sheaf
  intro t _
  have e := h _ (X.fromSpecStalk t)
  unfold evalAt at e
  rw [Scheme.fromSpecStalk_appTop] at e
  simp only [homOfLE_refl,op_id,Category.assoc] at e
  erw [CategoryTheory.Functor.map_id,Category.id_comp,Iso.inv_hom_id,Category.comp_id] at e
  exact e

abbrev vector (a : X ⟶ space (chartRing k i)) (j : Fin (d+1)) :=
  (coord a).hom (coordinate k i j)

theorem vector_self (a : X ⟶ space (chartRing k i)) : vector a i = 1 := by
  rw [vector,coordinate_self,map_one]

theorem vector_comp (u : Y ⟶ X) (a : X ⟶ space (chartRing k i)) (j : Fin (d+1)) :
    vector (u ≫ a) j = u.appTop.hom (vector a j) := by
  rw [vector,coord_spec]; rfl

theorem evaluated (p : Spec A ⟶ X) (a : X ⟶ space (chartRing k i)) :
    (p ≫ a) ≫ chartMap k i =
      affinePoint ((Spec.preimage (p ≫ a)).hom.comp (chartConstants k i))
        (fun j => evalAt p (vector a j)) i (by simp only [vector_self,map_one]) := by
  have e : (fun j => evalAt p (vector a j)) =
      (Spec.preimage (p ≫ a)).hom ∘ coordinate k i := funext fun _ => eval_coord ..
  simp only [e]
  rw [← affinePoint_natural (chartConstants k i) (coordinate k i) i (coordinate_self i)
    (Spec.preimage (p ≫ a)).hom,universal_coordinate]
  exact congrArg (· ≫ chartMap k i) (Spec.map_preimage _).symm

theorem vector_change (a : X ⟶ space (chartRing k i)) (b : X ⟶ space (chartRing k j))
    (h : a ≫ chartMap k i = b ≫ chartMap k j) (l : Fin (d+1)) :
    vector a j * vector b l = vector a l := by
  apply eval_ext
  intro A p
  have e : p ≫ a ≫ chartMap k i = p ≫ b ≫ chartMap k j := congrArg (p ≫ ·) h
  rw [← Category.assoc,← Category.assoc,evaluated,evaluated] at e
  rw [map_mul]
  exact (affinePoint_scale e.symm l).symm

end
end ConjectureE.SheafLift.Projective
