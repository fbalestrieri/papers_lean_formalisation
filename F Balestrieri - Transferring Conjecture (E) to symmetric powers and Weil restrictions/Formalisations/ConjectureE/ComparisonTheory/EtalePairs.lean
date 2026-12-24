import ConjectureE.ComparisonTheory.TestArrow

/-! # Pairs and refinements of étale tests -/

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

abbrev pairs (U : X.Etale) := pullback (toTop U) (toTop U)
abbrev left (U : X.Etale) : pairs U ⟶ U := pullback.fst (toTop U) (toTop U)
abbrev right (U : X.Etale) : pairs U ⟶ U := pullback.snd (toTop U) (toTop U)
abbrev pair (a b : U₁ ⟶ U) : U₁ ⟶ pairs U :=
  pullback.lift a b ((Brauer.terminalTest _).hom_ext _ _)

@[reassoc]
theorem pair_left (a b : U₁ ⟶ U) : pair a b ≫ left U = a := pullback.lift_fst ..
@[reassoc]
theorem pair_right (a b : U₁ ⟶ U) : pair a b ≫ right U = b := pullback.lift_snd ..

theorem pair_eta (a : U₁ ⟶ pairs U) : pair (a ≫ left U) (a ≫ right U) = a := by
  apply pullback.hom_ext
  · exact pair_left ..
  · exact pair_right ..

theorem pair_ext {a b : U₁ ⟶ pairs U} (h : a ≫ left U = b ≫ left U)
    (e : a ≫ right U = b ≫ right U) : a = b := pullback.hom_ext h e

theorem affine_pairs [IsAffine S] (p : X ⟶ S) [IsSeparated p] (U : X.Etale)
    [IsAffine U.left] : IsAffine (pairs U).left := by
  haveI : IsAffine ((𝟭 Scheme).obj U.left) := inferInstanceAs (IsAffine U.left)
  haveI : IsAffineHom (U.hom ≫ p) := isAffineHom_of_isAffine _
  haveI : IsAffineHom U.hom := IsAffineHom.of_comp U.hom p
  haveI : IsAffineHom (left U).left := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (left_square (toTop U) (toTop U)).flip (inferInstanceAs (IsAffineHom U.hom))
  exact isAffine_of_isAffineHom (left U).left

theorem affine_product [IsAffine U.left] [IsAffine U₁.left] [IsAffine U₂.left]
    (s : U ⟶ U₂) (t : U₁ ⟶ U₂) : IsAffine (pullback s t).left := by
  haveI : IsAffineHom t.left := isAffineHom_of_isAffine _
  haveI : IsAffineHom (pullback.fst s t).left :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (left_square s t).flip inferInstance
  exact isAffine_of_isAffineHom (pullback.fst s t).left

namespace Link

def pairsOver (a : Link i D U) : Link i (pairs D) (pairs U) where
  map := (left_square (toTop U) (toTop U)).lift ((left D).left ≫ a.map)
    ((right D).left ≫ a.map) (by
      change ((left D).left ≫ a.map) ≫ U.hom = ((right D).left ≫ a.map) ≫ U.hom
      rw [Category.assoc,Category.assoc,a.eq,← Category.assoc,← Category.assoc,
        MorphismProperty.Over.w,MorphismProperty.Over.w])
  eq := by
    rw [← MorphismProperty.Over.w (left U),← Category.assoc,show _ ≫ (left U).left =
      (left D).left ≫ a.map from (left_square _ _).lift_fst ..,Category.assoc,a.eq,
      ← Category.assoc,MorphismProperty.Over.w]

theorem pairs_left (a : Link i D U) : Rel a.pairsOver a (left U) (left D) :=
  (left_square _ _).lift_fst ..

theorem pairs_right (a : Link i D U) : Rel a.pairsOver a (right U) (right D) :=
  (left_square _ _).lift_snd ..

theorem pairs_cart {a : Link i D U} (ha : a.Cartesian) : a.pairsOver.Cartesian := by
  have h : IsPullback a.pairsOver.map (left D).left (left U).left a.map := by
    apply IsPullback.of_right _ a.pairs_left (left_square (toTop U) (toTop U)).flip
    rw [show a.pairsOver.map ≫ (right U).left = _ from a.pairs_right]
    change IsPullback _ _ U.hom (a.map ≫ U.hom)
    rw [a.eq]
    exact (left_square (toTop D) (toTop D)).flip.paste_horiz ha
  have C := h.paste_vert ha
  rw [MorphismProperty.Over.w,MorphismProperty.Over.w] at C
  exact C

theorem rel_pair {a : Link i D U} {b : Link i D₁ U₁}
    {s t : U₁ ⟶ U} {f g : D₁ ⟶ D} (hs : Rel b a s f) (ht : Rel b a t g) :
    Rel b a.pairsOver (pair s t) (pair f g) := by
  apply (left_square (toTop U) (toTop U)).hom_ext
  · change _ ≫ (left U).left = _ ≫ (left U).left
    rw [Category.assoc,Category.assoc,show _ ≫ (left U).left = _ from a.pairs_left,
      ← Category.assoc (pair f g).left,show (pair f g).left ≫ (left D).left = f.left from
        congrArg (fun l => l.left) (pair_left f g),
      show (pair s t).left ≫ (left U).left = s.left from
        congrArg (fun l => l.left) (pair_left s t)]
    exact hs
  · change _ ≫ (right U).left = _ ≫ (right U).left
    rw [Category.assoc,Category.assoc,show _ ≫ (right U).left = _ from a.pairs_right,
      ← Category.assoc (pair f g).left,show (pair f g).left ≫ (right D).left = g.left from
        congrArg (fun l => l.left) (pair_right f g),
      show (pair s t).left ≫ (right U).left = t.left from
        congrArg (fun l => l.left) (pair_right s t)]
    exact ht

end Link

end
end ConjectureE.SheafLift.Spread
