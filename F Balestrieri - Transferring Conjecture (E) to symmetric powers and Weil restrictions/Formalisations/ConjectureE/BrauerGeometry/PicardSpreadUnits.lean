import ConjectureE.DivisionTheory.DescentInjection

/-! # Spreading a trivialisation via regular units -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.BrauerGeometry.Picard
open Infinitesimal SheafLift SheafLift.Spread SheafLift.Spread.Link SheafLift.RootTrace
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
open CategoryTheory.Abelian Opposite
attribute [local instance] inverse_additive inverse_left
local notation "G" => multiplicativeGroup
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 890000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {X Y : Scheme.{0}} {i : Y ⟶ X}
variable {Ω : Type} [Field Ω] {S : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ space Ω}
    {η : space Ω ⟶ S} {U : X.Etale} {D : Y.Etale} {a : Link i D U}
variable {U₁ : X.Etale} {D₁ : Y.Etale} {b : Link i D₁ U₁}
    {s t : U₁ ⟶ U} {f g : D₁ ⟶ D}

theorem regular_units [IsAffine X] [IsAffine S] [Flat p] (h : IsPullback i q p η)
    (u : Γ(Y,⊤)ˣ) :
    ∃ (F : Stage η) (v : Γ(pullback p F.down,⊤)ˣ),
      (liftPoint h F).appTop.hom v.val = u.val := by
  obtain ⟨F,z,hz⟩ := regular_function h u.val
  obtain ⟨B,w,hw⟩ := regular_function (liftPoint_cart h F) u.inv
  let a := Spread.transition p F B
  let b := (transition_cart (p := p) F B).isoPullback.hom
  let r := liftPoint h (F.comp B)
  have he : r ≫ b = liftPoint (liftPoint_cart h F) B := by
    apply pullback.hom_ext
    · rw [Category.assoc,show b ≫ _ = _ from (transition_cart (p := p) F B).isoPullback_hom_fst,
        liftPoint_fst]
      exact liftPoint_transition h F B
    · rw [Category.assoc,show b ≫ _ = _ from (transition_cart (p := p) F B).isoPullback_hom_snd,
        liftPoint_snd]
      exact (liftPoint_snd (liftPoint_cart h F) B).symm
  have hr : r.appTop.hom (a.appTop.hom z) = u.val := by
    change (a.appTop ≫ r.appTop).hom z = _
    rw [← Scheme.Hom.comp_appTop,show r ≫ a = _ from liftPoint_transition h F B,hz]
  have hs : r.appTop.hom (b.appTop.hom w) = u.inv := by
    change (b.appTop ≫ r.appTop).hom w = _
    rw [← Scheme.Hom.comp_appTop,he,hw]
  have hi : Function.Injective r.appTop.hom := (Link.top r).in_generic
    (liftPoint_cart h (F.comp B)) (top_cart r)
  have hm : a.appTop.hom z * b.appTop.hom w = 1 := by
    apply hi
    rw [map_mul,hr,hs,map_one,u.val_inv]
  exact ⟨F.comp B,⟨_,_,hm,(mul_comm _ _).trans hm⟩,hr⟩

abbrev coeff (a : Link i D U) := Pic.onUnitsMap i a.map a.eq

theorem unit_pull (a : Link i D U) (x : Γ(U.left,⊤)ˣ) :
    (coeff a).coeff (unitSection X U x) =
      unitSection Y D (Units.map a.map.appTop.hom.toMonoidHom x) := pull_units i _ _ x

theorem coeff_injective [IsAffine S] [IsIntegral S] [IsDominant η] [Flat p]
    (h : IsPullback i q p η) (a : Link i D U) (ha : a.Cartesian) :
    Function.Injective (coeff a).coeff := by
  intro x y he
  obtain ⟨u,rfl⟩ := unit_image U x
  obtain ⟨v,rfl⟩ := unit_image U y
  rw [unit_pull,unit_pull] at he
  have E := (sectionsUnits D).injective he
  exact congrArg (unitSection X U) (Units.ext (a.in_generic h ha (congrArg (fun w : Additive Γ(D.left,⊤)ˣ => w.toMul.val) E)))

theorem coeff_square (hs : Rel b a s f) : (coeff b).Square (coeff a) s f :=
  ChainMap.square i _ _ _ _ _ s f hs

theorem coeff_chain {T : Scheme.{0}} {E : T.Etale} {j : T ⟶ Y} {r : T ⟶ X}
    (a : Link i D U) (b : Link j E D) (e : j ≫ i = r) (x : Sec (G X) U) :
    (coeff (chain a b e)).coeff x = (coeff b).coeff ((coeff a).coeff x) := by
  obtain ⟨u,rfl⟩ := unit_image U x
  rw [unit_pull,unit_pull,unit_pull]
  apply congrArg (unitSection T E)
  apply Units.ext
  change (b.map ≫ a.map).appTop.hom _ = _
  rw [Scheme.Hom.comp_appTop]
  rfl

theorem coefficient [IsAffine S] [IsAffine U.left] [Flat p] (h : IsPullback i q p η)
    (a : Link i D U) (ha : a.Cartesian) (x : Sec (G Y) D) :
    ∃ (F : Stage η) (y : Sec (G _) (changed (lower p F) U)),
      (coeff (a.extend h F)).coeff y = x := by
  obtain ⟨u,rfl⟩ := unit_image D x
  obtain ⟨F,y,hy⟩ := regular_units (IsPullback.paste_vert ha h) u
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
  refine ⟨F,unitSection _ _ (Units.map z.appTop.hom.toMonoidHom y),?_⟩
  rw [unit_pull]
  apply congrArg (unitSection Y D)
  apply Units.ext
  change (z.appTop ≫ (a.extend h F).map.appTop).hom y.val = _
  rw [← Scheme.Hom.comp_appTop,e,hy]

end
end ConjectureE.BrauerGeometry.Picard
