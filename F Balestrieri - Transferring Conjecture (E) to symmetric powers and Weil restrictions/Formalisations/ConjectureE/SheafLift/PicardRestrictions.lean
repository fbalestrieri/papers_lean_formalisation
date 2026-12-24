import ConjectureE.SheafLift.RestrictionDescent

/-! # First cohomology of units and restriction of representatives -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Pic
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {U V W : X.Etale}
local notation "G" => multiplicativeGroup
attribute [local instance] inverse_additive inverse_left

abbrev H (X : Scheme.{0}) := Sheaf.H.{0} (G X) 1
abbrev Rep (X : Scheme.{0}) := integers X ⟶ nextObj (G X)
abbrev cls (z : Rep X) : H X := shift (Ext.mk₀.{0} z)

abbrev inverse (p : Y ⟶ X) (z : Rep X) : Rep Y :=
  pullGlobal p (mapNext (etaleInverseImage p) (inverseImageUnits p)) z

theorem onto (c : H X) : ∃ z : Rep X, cls z = c := by
  obtain ⟨b,rfl⟩ := shift_surjective 0 c
  obtain ⟨g,rfl⟩ := Ext.addEquiv₀.symm.surjective b
  exact ⟨g,rfl⟩

theorem pull_cls (p : Y ⟶ X) (z : Rep X) :
    cohomologicalPullback p 1 (cls z) = cls (inverse p z) := by
  change extPost (extPre ((inverseImageConstant p).inv.app Z)
    ((shift (Ext.mk₀.{0} z)).mapExactFunctor (etaleInverseImage p))) (inverseImageUnits p) = _
  rw [← pre_post,shift_map,Ext.mapExactFunctor_mk₀,extPost,Ext.mk₀_comp_mk₀]
  unfold extPre cls shift
  rw [← Ext.comp_assoc _ _ _ rfl rfl rfl,Ext.mk₀_comp_mk₀]

def Trivial (z : Rep X) (U : X.Etale) : Prop :=
  ∃ x : Sec (mid (G X)) U, atTest (proj (G X)) U x = value z U

theorem cls_zero (z : Rep X) : cls z = 0 ↔ Trivial z (Brauer.topTest X) := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := shift_zero z h
    exact ⟨value y _,by rw [← hy]; rfl⟩
  rintro ⟨x,hx⟩
  obtain ⟨y,rfl⟩ := (sections _).surjective x
  have e : y ≫ proj (G X) = z := (sections _).injective hx
  rw [← e,cls,shift,← Ext.mk₀_comp_mk₀,Ext.comp_assoc_of_second_deg_zero]
  have hz : (Ext.mk₀.{0} (proj (G X))).comp (exact_row (G X)).extClass (zero_add 1) = 0 :=
    (exact_row (G X)).comp_extClass
  rw [hz,Ext.comp_zero]

variable {D : Y.Etale}

abbrev onUnitsMap (p : Y ⟶ X) (i : D.left ⟶ U.left) (e : i ≫ U.hom = D.hom ≫ p) :=
  ChainMap.fromPull p (inverseImageUnits p) i e

theorem at_proj (p : Y ⟶ X) (i : D.left ⟶ U.left) (e : i ≫ U.hom = D.hom ≫ p)
    {z : Rep X} {x : Sec (mid (G X)) U} (h : atTest (proj (G X)) U x = value z U) :
    atTest (proj (G Y)) D ((onUnitsMap p i e).zero x) = value (inverse p z) D := by
  have E := pull_map p _ _ _ _ (mapNext_comm _ (inverseImageUnits p)) i e x
  rw [← show _ = atTest (proj (G Y)) D ((onUnitsMap p i e).zero x) from E,h,pull_value]

theorem restrict_zero {z : Rep X} (h : Trivial z U) :
    cohomologicalPullback U.hom 1 (cls z) = 0 := by
  obtain ⟨x,hx⟩ := h
  rw [pull_cls,cls_zero]
  let i : (Brauer.topTest U.left).left ⟶ U.left := 𝟙 _
  have e : i ≫ U.hom = (Brauer.topTest U.left).hom ≫ U.hom := rfl
  exact ⟨_,at_proj U.hom i e hx⟩

open Restriction

theorem trivial_of_zero [Mono U.hom] {z : Rep X}
    (h : cohomologicalPullback U.hom 1 (cls z) = 0) : Trivial z U := by
  rw [pull_cls,cls_zero] at h
  obtain ⟨x,hx⟩ := h
  let v : Nonempty (U ⟶ U) := ⟨𝟙 U⟩
  let T := localTest v
  let w := atTest (Injective.ι (nextObj (G X))) U (value z U)
  have he : (compare (inverseImageUnits U.hom) v).first w =
      atTest (step (G U.left)) T (onTest x T) := by
    have e : (𝟙 U.left) ≫ U.hom = T.hom ≫ U.hom :=
      (Category.id_comp _).trans (localTest_comp v).symm
    have E := pull_map (U := U) (V := T) U.hom _ _ _ _
      (mapMid_comm _ (mapNext _ (inverseImageUnits U.hom))) (𝟙 U.left) e (value z U)
    rw [step_apply,onTest]
    erw [natural,hx,res_value]
    exact E.trans (congrArg (atTest (Injective.ι (nextObj (G U.left))) T)
      (pull_value (U := U) (V := T) U.hom (mapNext _ (inverseImageUnits U.hom)) z (𝟙 U.left) e))
  obtain ⟨a,ha,_⟩ := (compatible_units U).lift v w (onTest x T) (proj_zero _ _ _) he
  exact ⟨a,atTest_injective (Injective.ι (nextObj (G X))) _ ha⟩

end
end ConjectureE.SheafLift.Pic
