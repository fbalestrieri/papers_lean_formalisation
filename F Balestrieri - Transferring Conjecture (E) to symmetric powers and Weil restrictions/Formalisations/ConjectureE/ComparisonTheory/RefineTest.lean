import ConjectureE.ComparisonTheory.EtalePairs

/-! # Refining étale covers of the vertex and edge schemes -/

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

theorem affine [IsAffineHom i] [IsAffine U.left] (a : Link i D U) (ha : a.Cartesian) :
    IsAffine D.left := by
  haveI : IsAffineHom a.map := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.flip ha) inferInstance
  exact isAffine_of_isAffineHom a.map

theorem refine_test [IsAffineHom i] [IsAffine D.left] [IsAffine U.left] [IsAffine U₁.left]
    (a : Link i D U) (s : U₁ ⟶ U) [Surjective s.left] :
    ∃ (D₁ : Y.Etale) (_ : IsAffine D₁.left) (t : D₁ ⟶ D) (_ : Surjective t.left)
      (b : Link i D₁ U₁), Rel b a s t := by
  let f := toChanged i a.map a.eq
  let g := changeMap i s
  let t := pullback.snd g f
  let z := pullback.fst g f
  haveI : IsAffine (changed i U).left := (canonical i U).affine (canonical_cart ..)
  haveI : IsAffine (changed i U₁).left := (canonical i U₁).affine (canonical_cart ..)
  haveI : Surjective g.left := MorphismProperty.of_isPullback (P := @Surjective)
    (etaleBaseChange_square i s) inferInstance
  haveI : Surjective t.left := MorphismProperty.of_isPullback (P := @Surjective)
    (left_square g f) inferInstance
  refine ⟨_,affine_product g f,t,inferInstance,(canonical i U₁).pre z,?_⟩
  change (z.left ≫ projTest i U₁) ≫ s.left = t.left ≫ a.map
  rw [Category.assoc,(etaleBaseChange_square i s).w,← Category.assoc]
  have e : z.left ≫ (changeMap i s).left = t.left ≫ f.left := (left_square g f).w
  rw [e,Category.assoc,toChanged_fst]

theorem refine_edges [IsAffineHom i] [IsAffine (pairs D).left] [IsAffine (pairs U).left]
    [IsAffine U₁.left] (a : Link i D U) (s t : U₁ ⟶ U) [Surjective (pair s t).left] :
    ∃ (D₁ : Y.Etale) (_ : IsAffine D₁.left) (l r : D₁ ⟶ D) (_ : Surjective (pair l r).left)
      (b : Link i D₁ U₁), Rel b a s l ∧ Rel b a t r := by
  obtain ⟨D₁,hD,z,hz,b,hb⟩ := refine_test a.pairsOver (pair s t)
  have hl := hb.comp a.pairs_left
  have hr := hb.comp a.pairs_right
  rw [pair_left] at hl
  rw [pair_right] at hr
  exact ⟨_,hD,z ≫ left D,z ≫ right D,by rw [pair_eta]; exact hz,b,hl,hr⟩

theorem change_cover (i : Y ⟶ X) (U : X.Etale) [Surjective U.hom] :
    Surjective (changed i U).hom :=
  MorphismProperty.of_isPullback (P := @Surjective) (IsPullback.of_hasPullback U.hom i) inferInstance

theorem change_pair (i : Y ⟶ X) (s t : U₁ ⟶ U) [Surjective (pair s t).left] :
    Surjective (pair (changeMap i s) (changeMap i t)).left :=
  MorphismProperty.of_isPullback (P := @Surjective)
    ((rel_pair (rel_canonical i s) (rel_canonical i t)).cart (canonical_cart i U₁)
      (pairs_cart (canonical_cart i U))) inferInstance

end Link

end
end ConjectureE.SheafLift.Spread
