import ConjectureE.SheafLift.ChartExtension

/-! # Fibre products of charts over a finite level -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ space k} {E F : Level k}

namespace ChartAt
variable {C D B : ChartAt p E} (a : Arrow C B) (b : Arrow D B)

def productMap : (pullback a.high b.high).left ⟶ (pullback a.low b.low).left :=
  (left_square _ _).lift ((pullback.fst a.high b.high).left ≫ C.g)
    ((pullback.snd a.high b.high).left ≫ D.g) (by
      rw [Category.assoc,Category.assoc,a.w,b.w,← Category.assoc,← Category.assoc,
        (left_square a.high b.high).w])

theorem productMap_fst :
    productMap a b ≫ (pullback.fst a.low b.low).left =
      (pullback.fst a.high b.high).left ≫ C.g := (left_square _ _).lift_fst ..

theorem productMap_snd :
    productMap a b ≫ (pullback.snd a.low b.low).left =
      (pullback.snd a.high b.high).left ≫ D.g := (left_square _ _).lift_snd ..

theorem productMap_cart :
    IsPullback (productMap a b) (pullback.fst a.high b.high).left
      (pullback.fst a.low b.low).left C.g := by
  apply IsPullback.of_right _ (productMap_fst a b) (left_square a.low b.low).flip
  rw [productMap_snd,a.w]
  exact ((left_square a.high b.high).flip.paste_horiz b.cart)

theorem product_level :
    IsPullback (productMap a b) (pullback a.high b.high).hom
      (pullback.fst a.low b.low ≫ C.proj).left (toLevel p E) := by
  have H := (productMap_cart a b).paste_vert C.level_cart
  rw [MorphismProperty.Over.w] at H
  exact H

def product : ChartAt p E := fromArrow _ _ (product_level a b)

theorem product_proj : (product a b).proj = pullback.fst a.low b.low ≫ C.proj :=
  from_proj _ _ _

def left : Arrow (product a b) C where
  low := pullback.fst a.low b.low
  high := pullback.fst a.high b.high
  level := (product_proj a b).symm
  w := productMap_fst a b

def right : Arrow (product a b) D where
  low := pullback.snd a.low b.low
  high := pullback.snd a.high b.high
  level := by rw [product_proj,← b.level,← Category.assoc,← pullback.condition,Category.assoc,a.level]
  w := productMap_snd a b

theorem product_low : (left a b).low ≫ a.low = (right a b).low ≫ b.low := pullback.condition

theorem product_high : (left a b).high ≫ a.high = (right a b).high ≫ b.high := pullback.condition

theorem product_affine [IsAffine C.T.left] [IsAffine D.T.left] (f : B.T.left ⟶ space k)
    [IsSeparated f] : IsAffine (product a b).T.left := by
  haveI : IsAffineHom (b.low.left ≫ f) := isAffineHom_of_isAffine _
  haveI : IsAffineHom b.low.left := IsAffineHom.of_comp b.low.left f
  haveI : IsAffineHom (pullback.fst a.low b.low).left :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (left_square _ _).flip inferInstance
  exact isAffine_of_isAffineHom (pullback.fst a.low b.low).left

theorem product_of_affines [IsAffine C.T.left] [IsAffine D.T.left] [IsAffine B.T.left] :
    IsAffine (product a b).T.left :=
  product_affine a b (B.T.hom ≫ p)

abbrev pairs (C : ChartAt p E) := product C.terminal C.terminal
abbrev first (C : ChartAt p E) := left C.terminal C.terminal
abbrev second (C : ChartAt p E) := right C.terminal C.terminal

instance pairs_affine [IsSeparated p] (C : ChartAt p E) [IsAffine C.T.left] :
    IsAffine C.pairs.T.left := by
  haveI : IsSeparated (extensionProjection E p) :=
    inferInstanceAs (IsSeparated (pullback.fst p (fieldExtensionMap E)))
  exact product_affine C.terminal C.terminal (extensionProjection E p ≫ p)

variable {R : ChartAt p E} {a b}

theorem Arrow.ext_low {a b : Arrow C D} (h : a.low = b.low) : a = b := by
  have hh : a.high = b.high := by
    apply MorphismProperty.Over.Hom.ext
    apply D.level_cart.hom_ext
    · rw [← a.w,← b.w,h]
    · exact (MorphismProperty.Over.w a.high).trans (MorphismProperty.Over.w b.high).symm
  cases a
  cases b
  congr

def Arrow.lift (l : Arrow R C) (m : Arrow R D)
    (e : l.low ≫ a.low = m.low ≫ b.low) : Arrow R (product a b) where
  low := pullback.lift l.low m.low e
  high := pullback.lift l.high m.high
    (congrArg Arrow.high (show l.comp a = m.comp b from Arrow.ext_low e))
  level := by rw [product_proj,pullback.lift_fst_assoc,l.level]
  w := by
    let u := pullback.lift l.low m.low e
    let v := pullback.lift l.high m.high
      (congrArg Arrow.high (show l.comp a = m.comp b from Arrow.ext_low e))
    change R.g ≫ u.left = v.left ≫ productMap a b
    apply (left_square a.low b.low).hom_ext
    · have h : u.left ≫ (pullback.fst a.low b.low).left = l.low.left :=
        congrArg (fun f => f.left) (show u ≫ pullback.fst a.low b.low = _ from pullback.lift_fst ..)
      have h' : v.left ≫ (pullback.fst a.high b.high).left = l.high.left :=
        congrArg (fun f => f.left) (show v ≫ pullback.fst a.high b.high = _ from pullback.lift_fst ..)
      rw [Category.assoc,h,Category.assoc,productMap_fst,← Category.assoc,h',l.w]
    · have h : u.left ≫ (pullback.snd a.low b.low).left = m.low.left :=
        congrArg (fun f => f.left) (show u ≫ pullback.snd a.low b.low = _ from pullback.lift_snd ..)
      have h' : v.left ≫ (pullback.snd a.high b.high).left = m.high.left :=
        congrArg (fun f => f.left) (show v ≫ pullback.snd a.high b.high = _ from pullback.lift_snd ..)
      rw [Category.assoc,h,Category.assoc,productMap_snd,← Category.assoc,h',m.w]

def pair (a b : Arrow D C) : Arrow D C.pairs := Arrow.lift a b (a.level.trans b.level.symm)

theorem pair_left (a b : Arrow D C) : (pair a b).low ≫ C.first.low = a.low :=
  pullback.lift_fst ..

theorem pair_right (a b : Arrow D C) : (pair a b).low ≫ C.second.low = b.low :=
  pullback.lift_snd ..

theorem pair_high_left (a b : Arrow D C) : (pair a b).high ≫ C.first.high = a.high :=
  pullback.lift_fst ..

theorem pair_high_right (a b : Arrow D C) : (pair a b).high ≫ C.second.high = b.high :=
  pullback.lift_snd ..

theorem pair_ext {T : X.Etale} {l m : T ⟶ C.pairs.T}
    (h : l ≫ C.first.low = m ≫ C.first.low) (h' : l ≫ C.second.low = m ≫ C.second.low) : l = m :=
  pullback.hom_ext h h'

theorem pair_up (a b : Arrow D C) (h : E ≤ F) :
    (pair (a.up h) (b.up h)).high = (pair a b).high := rfl

end ChartAt

end
end ConjectureE.SheafLift
