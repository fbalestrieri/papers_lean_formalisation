import ConjectureEGeometry.BrauerFunctorExt

/-! # Two connecting maps from an injective resolution -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 150000
set_option maxRecDepth 3500

universe w u₁ u₂ v₁ v₂
variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [EnoughInjectives C]
    {D : Type u₂} [Category.{v₂} D] [Abelian D] [EnoughInjectives D]

abbrev mid (A : C) := Injective.under A
abbrev nextObj (A : C) := cokernel (Injective.ι A)
abbrev proj (A : C) : mid A ⟶ nextObj A := cokernel.π (Injective.ι A)
abbrev row (A : C) := ShortComplex.mk _ _ (cokernel.condition (Injective.ι A))

theorem exact_row (A : C) : (row A).ShortExact :=
  { exact := ShortComplex.exact_cokernel (Injective.ι A) }

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {A : C} {B : D} (u : F.obj A ⟶ B)

def mapMid : F.obj (mid A) ⟶ mid B :=
  Injective.factorThru (u ≫ Injective.ι B) (F.map (Injective.ι A))

@[reassoc] theorem mapMid_comm :
    F.map (Injective.ι A) ≫ mapMid F u = u ≫ Injective.ι B := Injective.comp_factorThru ..

def nextCofork : CokernelCofork (F.map (Injective.ι A)) :=
  CokernelCofork.ofπ (mapMid F u ≫ proj B) (by
    rw [mapMid_comm_assoc,proj,cokernel.condition,comp_zero])

def mapNext : F.obj (nextObj A) ⟶ nextObj B :=
  ((exact_row A).map_of_exact F).gIsCokernel.desc (nextCofork F u)

@[reassoc] theorem mapNext_comm :
    F.map (proj A) ≫ mapNext F u = mapMid F u ≫ proj B :=
  ((exact_row A).map_of_exact F).gIsCokernel.fac (nextCofork F u) WalkingParallelPair.one

def mapRow : (row A).map F ⟶ row B where
  τ₁ := u
  τ₂ := mapMid F u
  τ₃ := mapNext F u
  comm₁₂ := (mapMid_comm F u).symm
  comm₂₃ := (mapNext_comm F u).symm

variable [HasExt.{w} C] [HasExt.{w} D] {X : C} {Y : D}

def shift {n : ℕ} (a : Ext.{w} X (nextObj A) n) : Ext.{w} X A (n+1) :=
  a.comp (exact_row A).extClass rfl

theorem shift_surjective (n : ℕ) (a : Ext.{w} X A (n+1)) :
    ∃ b : Ext.{w} X (nextObj A) n, shift b = a :=
  Ext.covariant_sequence_exact₁ X (exact_row A) a (Ext.eq_zero_of_injective _) rfl

theorem shift_map {n : ℕ} (a : Ext.{w} X (nextObj A) n) :
    extPost ((shift a).mapExactFunctor F) u =
      shift (extPost (a.mapExactFunctor F) (mapNext F u)) := by
  have he : ((exact_row A).map_of_exact F).extClass.comp (Ext.mk₀ u) (add_zero 1) =
      (Ext.mk₀ (mapNext F u)).comp (exact_row B).extClass (zero_add 1) :=
    ShortComplex.ShortExact.extClass_naturality _ _ (mapRow F u)
  unfold extPost shift
  rw [Ext.mapExactFunctor_comp,Ext.mapExactFunctor_extClass,
    Ext.comp_assoc_of_third_deg_zero]
  exact (congrArg (fun t : Ext.{w} (F.obj (nextObj A)) B 1 =>
    (a.mapExactFunctor F).comp t rfl) he).trans
      (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm

def classOf (a : X ⟶ nextObj (nextObj A)) : Ext.{w} X A 2 :=
  shift (shift (Ext.mk₀ a))

theorem represented (a : Ext.{w} X A 2) :
    ∃ b : X ⟶ nextObj (nextObj A), classOf b = a := by
  obtain ⟨b,rfl⟩ := shift_surjective 1 a
  obtain ⟨c,rfl⟩ := shift_surjective 0 b
  obtain ⟨f,rfl⟩ := Ext.addEquiv₀.symm.surjective c
  exact ⟨f,rfl⟩

theorem class_map (a : X ⟶ nextObj (nextObj A)) :
    extPost ((classOf.{w} a).mapExactFunctor F) u =
      classOf (F.map a ≫ mapNext F (mapNext F u)) := by
  rw [classOf,shift_map,shift_map,Ext.mapExactFunctor_mk₀,extPost,Ext.mk₀_comp_mk₀]
  rfl

theorem class_pre {Z : D} (f : Y ⟶ Z) (a : Z ⟶ nextObj (nextObj B)) :
    extPre f (classOf.{w} a) = classOf (f ≫ a) := by
  unfold extPre classOf shift
  rw [← Ext.comp_assoc _ _ _ (zero_add 1) rfl rfl,
    ← Ext.comp_assoc _ _ _ rfl rfl rfl,Ext.mk₀_comp_mk₀]

theorem class_eq {a b : X ⟶ nextObj (nextObj A)} (x : X ⟶ mid (nextObj A))
    (h : x ≫ proj (nextObj A) = a - b) :
    classOf.{w} a = classOf.{w} b := by
  apply sub_eq_zero.mp
  unfold classOf shift
  rw [sub_eq_add_neg,← Ext.neg_comp,← Ext.add_comp,← Ext.neg_comp,← Ext.add_comp,
    ← Ext.mk₀_neg,← Ext.mk₀_add,← sub_eq_add_neg,← h,← Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_second_deg_zero]
  have e : (Ext.mk₀.{w} (proj (nextObj A))).comp (exact_row (nextObj A)).extClass
      (zero_add 1) = 0 := (exact_row (nextObj A)).comp_extClass
  rw [e,Ext.comp_zero,Ext.zero_comp]

end
end ConjectureE.SheafLift
