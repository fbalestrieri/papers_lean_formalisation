import Mathlib.CategoryTheory.Adjunction.Evaluation
import ConjectureE.SheafLift.InjectiveSections
import Mathlib.Algebra.Category.Grp.AB

/-! # Evaluation and lifting compatible linear relations -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace ConjectureE.SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

universe u v
variable {C : Type v} [Category.{u} C]

theorem sum_mono (I : Type u) {A B : AddCommGrpCat.{u}} (f : A ⟶ B) [Mono f] :
    Mono (Sigma.desc (fun i : I => f ≫ Sigma.ι (fun _ : I => B) i)) := by
  let t : Discrete.functor (fun _ : I => A) ⟶ Discrete.functor (fun _ : I => B) :=
    Discrete.natTrans (fun _ => f)
  haveI : ∀ i, Mono (t.app i) := fun _ => inferInstanceAs (Mono f)
  haveI : Mono t := NatTrans.mono_of_mono_app t
  have e : Sigma.desc (fun i : I => f ≫ Sigma.ι (fun _ : I => B) i) = colim.map t := by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_desc]
    exact (colimit.ι_map t (Discrete.mk i)).symm
  rw [e]
  infer_instance

theorem injective_value (I : Cᵒᵖ ⥤ AddCommGrpCat.{u}) [Injective I] (T : C) :
    Injective (I.obj (op T)) := by
  haveI : (evaluationLeftAdjoint AddCommGrpCat.{u} (op T)).PreservesMonomorphisms := by
    constructor
    intro A B f hf
    haveI : ∀ Y, Mono (((evaluationLeftAdjoint AddCommGrpCat.{u} (op T)).map f).app Y) :=
      fun Y => sum_mono (op T ⟶ Y) f
    exact NatTrans.mono_of_mono_app _
  exact (evaluationAdjunctionRight AddCommGrpCat.{u} (op T)).map_injective I inferInstance

/-- Simultaneously solve all the triangle equations on which the trial
assignment is compatible with every change of test. -/
theorem adjust_three {I : Cᵒᵖ ⥤ AddCommGrpCat.{u}} [Injective I] (T : C)
    (a : ∀ (X : C), (X ⟶ T) → I.obj (op X)) :
    ∃ y : I.obj (op T), ∀ (X : C) (x v z : X ⟶ T) (d : I.obj (op X)),
      (∀ (Y : C) (f : Y ⟶ X), a Y (f ≫ x) + a Y (f ≫ v) - a Y (f ≫ z) = I.map f.op d) →
      I.map x.op y + I.map v.op y - I.map z.op y = d := by
  let s (X : Cᵒᵖ) : (freeTest T).obj X →+ I.obj X := FreeAbelianGroup.lift (a X.unop)
  obtain ⟨t,ht⟩ := natural_extension (P := freeTest T) (I := I) s
  let y := t.app (op T) (FreeAbelianGroup.of (𝟙 T))
  have he {X : C} (x : X ⟶ T) : I.map x.op y = t.app (op X) (FreeAbelianGroup.of x) := by
    dsimp only [y]
    rw [← NatTrans.naturality_apply]
    have eq : (freeTest T).map x.op (FreeAbelianGroup.of (𝟙 T)) = FreeAbelianGroup.of x := by
      change FreeAbelianGroup.map (fun v => x ≫ v) _ = _
      rw [free_map,Category.comp_id]
    rw [eq]
  refine ⟨y,fun X x v z d h => ?_⟩
  have hd : a X x + a X v - a X z = d := by
    simpa only [Category.id_comp,op_id,I.map_id,ConcreteCategory.id_apply] using h X (𝟙 X)
  rw [he,he,he,← map_add,← map_sub,ht]
  · simpa [s] using hd
  intro Y f
  change FreeAbelianGroup.lift (a Y.unop)
      (FreeAbelianGroup.map (fun v => f.unop ≫ v)
        (FreeAbelianGroup.of x + FreeAbelianGroup.of v - FreeAbelianGroup.of z)) =
    I.map f (FreeAbelianGroup.lift (a X)
      (FreeAbelianGroup.of x + FreeAbelianGroup.of v - FreeAbelianGroup.of z))
  simp only [map_sub,map_add,free_map,FreeAbelianGroup.lift_apply_of]
  rw [← map_add,← map_sub,hd]
  exact h Y.unop f.unop

end
end ConjectureE.SheafLift
