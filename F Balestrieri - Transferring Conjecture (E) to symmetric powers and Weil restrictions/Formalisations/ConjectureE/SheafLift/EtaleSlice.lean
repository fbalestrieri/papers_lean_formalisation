import ConjectureE.SheafLift.KummerTrace

/-! # Evaluation of resolution maps over an arbitrary étale test -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.SliceTest
open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 380000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable {U V W D : X.Etale} {A : Ab X} {B : Ab U.left}
    (u : (etaleInverseImage U.hom).obj A ⟶ B)
open Restriction (lift_near step_near)

abbrev localTest (i : V ⟶ U) : U.left.Etale :=
  MorphismProperty.Over.mk ⊤ i.left (etale_arrow _)

abbrev compare (i : V ⟶ U) : ChainMap A V B (localTest i) :=
  ChainMap.fromPull U.hom u (𝟙 V.left)
    ((Category.id_comp _).trans (MorphismProperty.Over.w i).symm)

abbrev along {i : V ⟶ U} {j : W ⟶ U} (a : V ⟶ W) (h : a ≫ j = i) :
    localTest i ⟶ localTest j :=
  MorphismProperty.Over.homMk a.left (congrArg (fun x => x.left) h)

theorem square {i : V ⟶ U} {j : W ⟶ U} (a : V ⟶ W) (h : a ≫ j = i) :
    (compare u i).Square (compare u j) a (along a h) :=
  ChainMap.square U.hom u _ _ _ _ a (along a h)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

theorem refine_local (i : V ⟶ U) {T : U.left.Etale} (b : T ⟶ localTest i) :
    ∃ (W : X.Etale) (a : W ⟶ V) (l : localTest (a ≫ i) ⟶ T),
      l ≫ b = along a (show a ≫ i = a ≫ i from rfl) ∧ Set.range b.left ⊆ Set.range a.left := by
  haveI := etale_arrow b
  let W : X.Etale := MorphismProperty.Over.mk ⊤ (b.left ≫ V.hom)
    (show Etale (b.left ≫ V.hom) by haveI := V.prop; infer_instance)
  let a : W ⟶ V := MorphismProperty.Over.homMk b.left rfl
  have e : (𝟙 T.left) ≫ T.hom = (localTest (a ≫ i)).hom :=
    (Category.id_comp _).trans (MorphismProperty.Over.w b).symm
  exact ⟨W,a,MorphismProperty.Over.homMk (𝟙 T.left) e,
    MorphismProperty.Over.Hom.ext (Category.id_comp _),Set.Subset.rfl⟩

def Compatible : Prop := ∀ (T : X.Etale) (i : T ⟶ U),
  Function.Bijective (compare u i).coeff

end
end ConjectureE.SheafLift.SliceTest
