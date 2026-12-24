import ConjectureE.Gabber.TensorProportionality

/-! # Scheme maps on local ring tests -/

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

abbrev P (k : Type) [Field k] (d : ℕ) := Proj (projGrading k d)

theorem local_inside [IsLocalRing R] (p : space R ⟶ X) (j : Y ⟶ X) [IsOpenImmersion j]
    (h : p (IsLocalRing.closedPoint R) ∈ Set.range j) :
    Set.range p ⊆ Set.range j := by
  have he := Scheme.preimage_eq_top_of_closedPoint_mem p (U := j.opensRange) h
  rintro _ ⟨t,rfl⟩
  change t ∈ p ⁻¹ᵁ j.opensRange
  rw [he]; trivial

theorem local_lift [IsLocalRing R] (p : space R ⟶ X) (C : X.OpenCover) :
    ∃ (i : C.I₀) (u : space R ⟶ C.X i), u ≫ C.f i = p := by
  obtain ⟨i,t,ht⟩ := C.exists_eq (p (IsLocalRing.closedPoint R))
  have h := local_inside p (C.f i) ⟨t,ht⟩
  exact ⟨i,IsOpenImmersion.lift _ _ h,IsOpenImmersion.lift_fac ..⟩

theorem local_affine_ext [IsAffine Y] {f g : X ⟶ Y}
    (h : ∀ (R : Type) [CommRing R] [IsLocalRing R] (p : space R ⟶ X), p ≫ f = p ≫ g) :
    f = g := by
  apply ext_of_isAffine
  ext s
  apply TopCat.Presheaf.section_ext X.sheaf
  intro t _
  have e := congrArg Scheme.Hom.appTop (h (X.presheaf.stalk t) (X.fromSpecStalk t))
  rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop,Scheme.fromSpecStalk_appTop] at e
  simp only [homOfLE_refl,op_id,← Category.assoc] at e
  have e := (cancel_mono _).mp e
  exact DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp ((cancel_mono _).mp e)) s

theorem local_ext {f g : X ⟶ Y}
    (h : ∀ (R : Type) [CommRing R] [IsLocalRing R] (p : space R ⟶ X), p ≫ f = p ≫ g) :
    f = g := by
  have he (x : X) : f x = g x := by
    have e := congrArg (fun m => m (IsLocalRing.closedPoint (X.presheaf.stalk x)))
      (h (X.presheaf.stalk x) (X.fromSpecStalk x))
    have ex : X.fromSpecStalk x (IsLocalRing.closedPoint (X.presheaf.stalk x)) = x :=
      Scheme.fromSpecStalk_closedPoint
    change f (X.fromSpecStalk x _) = g (X.fromSpecStalk x _) at e
    rw [ex] at e
    exact e
  let C : Y.OpenCover := Y.affineCover
  apply Scheme.Cover.hom_ext (C.pullback₁ f)
  intro i
  let l := pullback.fst f (C.f i)
  let r := pullback.snd f (C.f i)
  have hl : l ≫ f = r ≫ C.f i := pullback.condition
  have hs : Set.range (l ≫ g) ⊆ Set.range (C.f i) := by
    rintro _ ⟨t,rfl⟩
    refine ⟨r t,?_⟩
    change (r ≫ C.f i) t = _
    rw [← hl,Scheme.Hom.comp_apply,he]
    rfl
  let s := IsOpenImmersion.lift _ _ hs
  have hr : r = s := by
    haveI : IsAffine (C.X i) := inferInstanceAs (IsAffine (Y.affineCover.X i))
    apply local_affine_ext
    intro R _ _ p
    rw [← cancel_mono (C.f i),Category.assoc,Category.assoc,
      ← hl,show s ≫ C.f i = l ≫ g from IsOpenImmersion.lift_fac ..,
      ← Category.assoc,← Category.assoc]
    exact h _ _
  change l ≫ f = l ≫ g
  rw [hl,hr]; exact IsOpenImmersion.lift_fac ..

end Param

end
end ConjectureE.Gabber
