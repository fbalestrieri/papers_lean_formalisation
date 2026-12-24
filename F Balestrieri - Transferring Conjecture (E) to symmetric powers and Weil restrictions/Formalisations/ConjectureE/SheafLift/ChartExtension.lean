import ConjectureE.SheafLift.BaseCharts

/-! # Maps, pullbacks and enlargement of field of definition of an étale chart -/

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

theorem left_pullback {U T V Z : X.Etale} {f : T ⟶ Z} {g : V ⟶ Z}
    {a : U ⟶ T} {b : U ⟶ V} (sq : IsPullback a b f g) :
    IsPullback a.left b.left f.left g.left :=
  sq.map (MorphismProperty.Over.forget @Etale ⊤ X ⋙ Over.forget X)

theorem left_square {T V Z : X.Etale} (f : T ⟶ Z) (g : V ⟶ Z) :
    IsPullback (pullback.fst f g).left (pullback.snd f g).left f.left g.left :=
  left_pullback (IsPullback.of_hasPullback ..)

namespace ChartAt
variable {C D B : ChartAt p E} {C' : ChartAt p F}

structure Arrow (C D : ChartAt p E) where
  low : C.T ⟶ D.T
  high : C.V ⟶ D.V
  level : low ≫ D.proj = C.proj
  w : C.g ≫ low.left = high.left ≫ D.g

theorem Arrow.cart (a : Arrow C D) : IsPullback C.g a.high.left a.low.left D.g := by
  apply IsPullback.of_bot _ a.w D.level_cart
  have he : a.low.left ≫ D.proj.left = C.proj.left := congrArg (fun m => m.left) a.level
  rw [MorphismProperty.Over.w,he]
  exact C.level_cart

theorem Arrow.square (a : Arrow C D) (n : ℕ) :
    (C.map n).Square (D.map n) a.low a.high :=
  rootsSquare n _ _ _ _ _ _ _ a.w

def Arrow.comp (a : Arrow C D) (b : Arrow D B) : Arrow C B where
  low := a.low ≫ b.low
  high := a.high ≫ b.high
  level := by rw [Category.assoc,b.level,a.level]
  w := by
    change C.g ≫ a.low.left ≫ b.low.left = (a.high.left ≫ b.high.left) ≫ B.g
    rw [← Category.assoc,a.w,Category.assoc,b.w,Category.assoc]

theorem Arrow.surj (a : Arrow C D) [Surjective a.high.left] :
    Surjective a.low.left := by
  haveI : Surjective (C.g ≫ a.low.left) := by rw [a.w]; infer_instance
  exact Surjective.of_comp C.g _

def terminal (C : ChartAt p E) : Arrow C (base p E) where
  low := C.proj
  high := MorphismProperty.Over.homMk C.V.hom (Category.comp_id _)
  level := by
    have e : (base p E).proj = 𝟙 (baseTest p E) := by
      apply MorphismProperty.Over.Hom.ext
      apply pullback.hom_ext
      · exact (MorphismProperty.Over.w _).trans (Category.id_comp _).symm
      · exact (base p E).proj_snd.trans (Category.id_comp _).symm
    rw [e]
    exact Category.comp_id _
  w := C.cross_level

variable (C) (h : E ≤ F)

abbrev projUp := pullback.snd C.proj (down p h)
abbrev back := pullback.fst C.proj (down p h)

def extendMap : C.V.left ⟶ (pullback C.proj (down p h)).left :=
  (left_square C.proj (down p h)).lift C.g (C.V.hom ≫ toLevel p F)
    (by rw [C.cross_level,Category.assoc,down_level])

theorem extend_back : C.extendMap h ≫ (C.back h).left = C.g :=
  (left_square _ _).lift_fst ..

theorem extend_proj : C.extendMap h ≫ (C.projUp h).left = C.V.hom ≫ toLevel p F :=
  (left_square _ _).lift_snd ..

theorem extend_cart : IsPullback (C.extendMap h) C.V.hom (C.projUp h).left (toLevel p F) := by
  apply IsPullback.of_right _ (C.extend_proj h) (left_square C.proj (down p h))
  rw [C.extend_back,down_level]
  exact C.level_cart

def up := fromArrow (C.projUp h) (C.extendMap h) (C.extend_cart h)

theorem up_proj : (C.up h).proj = C.projUp h := from_proj _ _ (C.extend_cart h)

theorem back_level : C.back h ≫ C.proj = (C.up h).proj ≫ down p h := by
  rw [up_proj]
  exact pullback.condition

theorem up_square (n : ℕ) : ((C.up h).map n).Square (C.map n) (C.back h) (𝟙 C.V) :=
  rootsSquare n _ _ _ _ _ _ _ ((C.extend_back h).trans (Category.id_comp _).symm)

theorem back_affine : IsAffineHom (C.back h).left := by
  have h₀ : IsAffineHom (down p h).left :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (scalarMap_square p (embedding h)).flip
      (inferInstanceAs (IsAffineHom (spec (embedding h).toRingHom)))
  exact MorphismProperty.of_isPullback (P := @IsAffineHom) (left_square _ _).flip h₀

instance up_affine [IsAffine C.T.left] : IsAffine (C.up h).T.left := by
  haveI := C.back_affine h
  exact isAffine_of_isAffineHom (C.back h).left

variable {C}

def Arrow.upLow (a : Arrow C D) (h : E ≤ F) : (C.up h).T ⟶ (D.up h).T :=
  pullback.lift (C.back h ≫ a.low) (C.projUp h)
    (by rw [Category.assoc,a.level]; exact pullback.condition)

theorem Arrow.up_fst (a : Arrow C D) (h : E ≤ F) :
    (a.upLow h).left ≫ (D.back h).left = (C.back h).left ≫ a.low.left :=
  congrArg (fun m => m.left) (show a.upLow h ≫ D.back h = C.back h ≫ a.low from
    pullback.lift_fst ..)

theorem Arrow.up_snd (a : Arrow C D) (h : E ≤ F) :
    (a.upLow h).left ≫ (D.projUp h).left = (C.projUp h).left :=
  congrArg (fun m => m.left) (show a.upLow h ≫ D.projUp h = C.projUp h from
    pullback.lift_snd ..)

def Arrow.up (a : Arrow C D) (h : E ≤ F) : Arrow (C.up h) (D.up h) where
  low := a.upLow h
  high := a.high
  level := by rw [up_proj,up_proj]; exact pullback.lift_snd ..
  w := by
    change C.extendMap h ≫ (a.upLow h).left = a.high.left ≫ D.extendMap h
    apply (left_square D.proj (down p h)).hom_ext
    · change _ ≫ (D.back h).left = _ ≫ (D.back h).left
      rw [Category.assoc,Category.assoc,D.extend_back,a.up_fst,← Category.assoc,C.extend_back,a.w]
    · change _ ≫ (D.projUp h).left = _ ≫ (D.projUp h).left
      rw [Category.assoc,Category.assoc,D.extend_proj,a.up_snd,C.extend_proj,
        ← Category.assoc,MorphismProperty.Over.w]

theorem Arrow.up_back (a : Arrow C D) (h : E ≤ F) :
    (a.up h).low ≫ D.back h = C.back h ≫ a.low := pullback.lift_fst ..

end ChartAt

end
end ConjectureE.SheafLift
