import ConjectureE.ComparisonTheory.TestSection
import ConjectureE.ComparisonTheory.TestArrow

/-! # Spreading a relative affine cover on the small étale site -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Spread
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {Ω : Type} [Field Ω] {X Y S T V W : Scheme.{0}}
    {P Q L M : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ space Ω} {i : Y ⟶ X}
    {η : space Ω ⟶ S}

variable {U U₁ U₂ U₃ : X.Etale} {D D₁ D₂ D₃ : Y.Etale}
    {E E₁ E₂ E₃ : T.Etale} {j : T ⟶ Y} {n : ℕ}

namespace Link

theorem Rel.extend {a : Link i D U} {b : Link i D₁ U₁} {s : U ⟶ U₁} {t : D ⟶ D₁}
    (e : Rel a b s t) (h : IsPullback i q p η) (F : Stage η) :
    Rel (a.extend h F) (b.extend h F) (changeMap (lower p F) s) t := by
  apply pullback.hom_ext
  · change _ ≫ projTest (lower p F) U₁ = _ ≫ projTest (lower p F) U₁
    rw [Category.assoc,← (etaleBaseChange_square _ s).w,← Category.assoc,
      extend_map,Category.assoc,extend_map]
    exact e
  · change _ ≫ (changed (lower p F) U₁).hom = _ ≫ (changed (lower p F) U₁).hom
    rw [Category.assoc,MorphismProperty.Over.w,Link.eq,Category.assoc,Link.eq,
      ← Category.assoc,MorphismProperty.Over.w]

def atBase (U : X.Etale) (p : X ⟶ S) (F : Stage η) :
    (changed (lower p F) U).left ≅ pullback (U.hom ≫ p) F.down :=
  ((IsPullback.of_hasPullback U.hom (lower p F)).paste_vert
    (IsPullback.of_hasPullback p F.down)).isoPullback

theorem extend_over (a : Link i D U) (ha : a.Cartesian) (h : IsPullback i q p η) (F : Stage η) :
    (a.extend h F).map ≫ (atBase U p F).hom = liftPoint (IsPullback.paste_vert ha h) F := by
  let V := changed (lower p F) U
  have C : IsPullback (projTest (lower p F) U) (V.hom ≫ pullback.snd p F.down)
      (U.hom ≫ p) F.down := (IsPullback.of_hasPullback U.hom (lower p F)).paste_vert (IsPullback.of_hasPullback p F.down)
  change _ ≫ C.isoPullback.hom = _
  apply pullback.hom_ext
  · rw [Category.assoc,C.isoPullback_hom_fst,extend_map,liftPoint_fst]
  · rw [Category.assoc,C.isoPullback_hom_snd,← Category.assoc,
      show (a.extend h F).map ≫ V.hom = _ from (a.extend h F).eq,
      Category.assoc,liftPoint_snd,liftPoint_snd,Category.assoc]

theorem model [IsAffine S] [IsLocallyNoetherian S] [LocallyOfFiniteType p]
    [IsAffine U.left] [IsAffine D₁.left] (h : IsPullback i q p η) (a : Link i D U)
    (ha : a.Cartesian) (t : D₁ ⟶ D) [Surjective t.left] :
    ∃ (F : Stage η) (L : (pullback p F.down).Etale) (_ : IsAffine L.left)
      (s : L ⟶ changed (lower p F) U) (_ : Surjective s.left)
      (b : Link (liftPoint h F) D₁ L), b.Cartesian ∧ Rel b (a.extend h F) s t := by
  haveI := etale_arrow t
  obtain ⟨F,Z,hZ,j,r,hr,hs,hsq⟩ := affine_cover (IsPullback.paste_vert ha h) t.left
  let V := changed (lower p F) U
  let v := r ≫ (atBase U p F).inv
  let L : (pullback p F.down).Etale :=
    MorphismProperty.Over.mk ⊤ (v ≫ V.hom) (inferInstance : Etale (v ≫ V.hom))
  let s : L ⟶ V := MorphismProperty.Over.homMk v rfl
  have cart : IsPullback j t.left v (a.extend h F).map := by
    refine hsq.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (atBase U p F).symm
      (by simp) (by simp) (by simp [v]) ?_
    rw [← extend_over a ha h F]
    simp
  have H := cart.paste_vert (show IsPullback (a.extend h F).map D.hom V.hom (liftPoint h F)
    from extend_cart ha h F)
  rw [MorphismProperty.Over.w] at H
  exact ⟨F,L,hZ,s,inferInstanceAs (Surjective v),⟨j,H.w⟩,H,cart.w⟩

end Link

end
end ConjectureE.SheafLift.Spread
