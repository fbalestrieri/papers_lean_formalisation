import ConjectureE.GeometricCohomology.OverInjective
import ConjectureE.SheafLift.KummerTests

/-! # The étale site above a test object -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.SliceTest
open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 720000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable (U : X.Etale)

abbrev ambient : U.left.Etale ⥤ X.Etale :=
  MorphismProperty.Over.map ⊤ U.prop

abbrev arrow (V : U.left.Etale) : (ambient U).obj V ⟶ U :=
  MorphismProperty.Over.homMk V.hom rfl

def sliceIn : U.left.Etale ⥤ Over U where
  obj V := Over.mk (arrow U V)
  map i := Over.homMk ((ambient U).map i)
    (MorphismProperty.Over.Hom.ext (MorphismProperty.Over.w i))
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

def sliceOut : Over U ⥤ U.left.Etale where
  obj V := localTest V.hom
  map i := along i.left (Over.w i)
  map_id _ := MorphismProperty.Over.Hom.ext rfl
  map_comp _ _ := MorphismProperty.Over.Hom.ext rfl

def sliceIso (V : Over U) : (sliceOut U ⋙ sliceIn U).obj V ≅ V :=
  Over.isoMk (MorphismProperty.Over.isoMk (Iso.refl V.left.left) (by
    exact (Category.id_comp _).trans (MorphismProperty.Over.w V.hom).symm))
    (MorphismProperty.Over.Hom.ext (Category.id_comp _))

def sliceEquiv : U.left.Etale ≌ Over U where
  functor := sliceIn U
  inverse := sliceOut U
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)
  counitIso := NatIso.ofComponents (sliceIso U) (by
    intro V W i
    apply Over.OverMorphism.ext
    apply MorphismProperty.Over.Hom.ext
    exact (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp V := by
    apply Over.OverMorphism.ext
    apply MorphismProperty.Over.Hom.ext
    exact Category.id_comp _

universe w
theorem ambient_compatible :
    CompatiblePreserving.{w} X.smallEtaleTopology (ambient U) where
  compatible {F Z _ _ hx Y₁ Y₂ W f₁ f₂ g₁ g₂ hg₁ hg₂ h} := by
    let V : Over U := Over.mk (f₁ ≫ arrow U Y₁)
    let e : V ⟶ (sliceIn U).obj Y₁ := Over.homMk f₁ rfl
    have hh : f₂ ≫ arrow U Y₂ = V.hom := by
      change f₂ ≫ ((sliceIn U).obj Y₂).hom = f₁ ≫ ((sliceIn U).obj Y₁).hom
      rw [← Over.w ((sliceIn U).map g₂),← Over.w ((sliceIn U).map g₁)]
      change _ ≫ (ambient U).map g₂ ≫ _ = _ ≫ (ambient U).map g₁ ≫ _
      rw [← Category.assoc,← Category.assoc,h]
    let d : V ⟶ (sliceIn U).obj Y₂ := Over.homMk f₂ hh
    let a : (sliceOut U).obj V ⟶ Y₁ := (sliceOut U).map e
    let b : (sliceOut U).obj V ⟶ Y₂ := (sliceOut U).map d
    have ha : a ≫ g₁ = b ≫ g₂ :=
      MorphismProperty.Over.Hom.ext (congrArg (fun m => m.left) h)
    have he := congrArg (F.obj.map (sliceIso U V).inv.left.op)
      (hx a b hg₁ hg₂ ha)
    change F.obj.map _ (F.obj.map _ _) = F.obj.map _ (F.obj.map _ _) at he
    rw [← Functor.map_comp_apply,← Functor.map_comp_apply] at he
    have eq {Y : U.left.Etale} (j : V ⟶ (sliceIn U).obj Y) :
        (sliceIso U V).inv.left ≫ (ambient U).map ((sliceOut U).map j) = j.left :=
      MorphismProperty.Over.Hom.ext (Category.id_comp _)
    change F.obj.map (((sliceIso U V).inv.left ≫ (ambient U).map ((sliceOut U).map e)).op) _ =
      F.obj.map (((sliceIso U V).inv.left ≫ (ambient U).map ((sliceOut U).map d)).op) _ at he
    rw [eq e,eq d] at he
    exact he

instance ambient_continuous : (ambient U).IsContinuous
    U.left.smallEtaleTopology X.smallEtaleTopology := by
  apply Functor.isContinuous_of_coverPreserving (ambient_compatible U)
  constructor
  intro V R hR
  apply (etaleSieve_cover_iff _ _).mpr
  intro x
  obtain ⟨W,a,w,ha,_,hw⟩ := (etaleSieve_cover_iff V R).mp hR x
  exact ⟨_,(ambient U).map a,w,⟨_,a,𝟙 _,ha,(Category.id_comp _).symm⟩,etale_arrow _,hw⟩

abbrev onSlice : Ab X ⥤ Ab U.left := (ambient U).sheafPushforwardContinuous _ _ _

theorem onSlice_injective (A : Ab X) [Injective A] :
    Injective ((onSlice U).obj A) := by
  haveI := injective_underlying A
  haveI := over_injective A.obj U
  haveI : Injective ((onSlice U).obj A).obj :=
    (CategoryTheory.Equivalence.congrLeft (E := AddCommGrpCat.{0}) (sliceEquiv U).op).toAdjunction.map_injective
      ((Over.forget U).op ⋙ A.obj) inferInstance
  constructor
  intro B D g f hf
  haveI : Mono f.hom := inferInstanceAs (Mono ((sheafToPresheaf _ _).map f))
  exact ⟨⟨Injective.factorThru g.hom f.hom⟩,Sheaf.hom_ext (Injective.comp_factorThru ..)⟩

end
end ConjectureE.SheafLift.SliceTest
