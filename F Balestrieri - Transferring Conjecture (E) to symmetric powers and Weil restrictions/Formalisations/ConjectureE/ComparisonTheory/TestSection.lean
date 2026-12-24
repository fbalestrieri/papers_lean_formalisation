import ConjectureE.ComparisonTheory.RegularFunction
import ConjectureE.ComparisonTheory.TestLink

/-! # Spreading a finite coefficient section and its test -/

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

local notation "μ" => KummerSequence.rootsOfUnity
variable {U U₁ U₂ U₃ : X.Etale} {D D₁ D₂ D₃ : Y.Etale}
    {E E₁ E₂ E₃ : T.Etale} {j : T ⟶ Y} {n : ℕ}

namespace Link

abbrev lower (p : X ⟶ S) (F : Stage η) := pullback.fst p F.down

def extend (a : Link i D U) (h : IsPullback i q p η) (F : Stage η) :
    Link (liftPoint h F) D (changed (lower p F) U) :=
  ⟨pullback.lift a.map (D.hom ≫ liftPoint h F)
    (show a.map ≫ U.hom = (D.hom ≫ liftPoint h F) ≫ lower p F by
      rw [Category.assoc,lower,liftPoint_fst,a.eq]),pullback.lift_snd ..⟩

@[reassoc]
theorem extend_map (a : Link i D U) (h : IsPullback i q p η) (F : Stage η) :
    (a.extend h F).map ≫ projTest (lower p F) U = a.map := pullback.lift_fst ..

theorem extend_cart {a : Link i D U} (ha : a.Cartesian) (h : IsPullback i q p η)
    (F : Stage η) : (a.extend h F).Cartesian := by
  apply IsPullback.of_right _ (a.extend h F).eq (IsPullback.of_hasPullback U.hom (lower p F))
  rw [extend_map,lower,liftPoint_fst]
  exact ha

theorem function [IsAffine S] [IsAffine U.left]
    (h : IsPullback i q p η) (a : Link i D U) (ha : a.Cartesian) (x : Γ(D.left,⊤)) :
    ∃ (F : Stage η) (y : Γ((changed (lower p F) U).left,⊤)),
      (a.extend h F).map.appTop.hom y = x := by
  obtain ⟨F,y,hy⟩ := regular_function (IsPullback.paste_vert ha h) x
  let V := changed (lower p F) U
  let z := pullback.lift (projTest (lower p F) U) (V.hom ≫ pullback.snd p F.down)
    (show projTest (lower p F) U ≫ U.hom ≫ p = (V.hom ≫ pullback.snd p F.down) ≫ F.down by
      rw [← Category.assoc,projTest_w,Category.assoc,Category.assoc]
      exact congrArg (V.hom ≫ ·) (pullback.condition (f := p) (g := F.down)))
  have e : (a.extend h F).map ≫ z = liftPoint (IsPullback.paste_vert ha h) F := by
    apply pullback.hom_ext
    · rw [Category.assoc,show z ≫ _ = _ from pullback.lift_fst ..,extend_map,liftPoint_fst]
    · rw [Category.assoc,show z ≫ _ = _ from pullback.lift_snd ..,← Category.assoc,
        show (a.extend h F).map ≫ V.hom = _ from (a.extend h F).eq,
        Category.assoc,liftPoint_snd,liftPoint_snd,Category.assoc]
  refine ⟨F,z.appTop.hom y,?_⟩
  change (z.appTop ≫ (a.extend h F).map.appTop).hom y = x
  rw [← Scheme.Hom.comp_appTop,e,hy]

theorem coefficient [IsAffine S] [IsAffine U.left] [Flat p] (h : IsPullback i q p η)
    (a : Link i D U) (ha : a.Cartesian) (hn : 0 < n) (x : Sec (μ Y n) D) :
    ∃ (F : Stage η) (y : Sec (μ _ n) (changed (lower p F) U)),
      ((a.extend h F).on n).coeff y = x := by
  obtain ⟨F,z,hz⟩ := a.function h ha (rootUnit n x)
  have hi := (a.extend h F).in_generic (liftPoint_cart h F) (extend_cart ha h F)
  have he : z ^ n = 1 := by
    apply hi
    rw [map_pow,hz,map_one,← Units.val_pow_eq_pow_val,rootUnit_pow]
    rfl
  exact ⟨F,root_from_unit n (liftPoint h F) _ (a.extend h F).eq hi x
    (IsUnit.of_pow_eq_one he hn.ne').unit (Units.ext hz)⟩

end Link

end
end ConjectureE.SheafLift.Spread
