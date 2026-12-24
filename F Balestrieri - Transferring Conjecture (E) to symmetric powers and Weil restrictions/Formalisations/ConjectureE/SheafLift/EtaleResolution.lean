import ConjectureE.SheafLift.DoubleShift
import ConjectureE.Brauer.BrauerAlgClosed

/-! # Étale cohomology in degree two by sections of an injective resolution -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 320000
set_option maxRecDepth 3500

abbrev Ab (X : Scheme.{0}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{0}
abbrev Z := AddCommGrpCat.of (ULift.{0} ℤ)
abbrev integers (X : Scheme.{0}) := (constantSheaf X.smallEtaleTopology _).obj Z

variable {X Y : Scheme.{0}} {A B : Ab X} {U V W : X.Etale}

abbrev Sec (A : Ab X) (U : X.Etale) := A.obj.obj (op U)
abbrev res (A : Ab X) (i : U ⟶ V) : Sec A V →+ Sec A U := (A.obj.map i.op).hom
abbrev atTest (m : A ⟶ B) (U : X.Etale) : Sec A U →+ Sec B U := (m.hom.app (op U)).hom

theorem res_comp (A : Ab X) (i : U ⟶ V) (j : V ⟶ W) (x : Sec A W) :
    res A i (res A j x) = res A (i ≫ j) x := by
  rw [res,res,res,op_comp,A.obj.map_comp]; rfl

theorem res_id (A : Ab X) (x : Sec A U) : res A (𝟙 U) x = x := by
  rw [res,op_id,A.obj.map_id]; rfl

theorem natural (m : A ⟶ B) (i : U ⟶ V) (x : Sec A V) :
    atTest m U (res A i x) = res B i (atTest m V x) :=
  NatTrans.naturality_apply m.hom i.op _

theorem atTest_injective (m : A ⟶ B) [Mono m] (U : X.Etale) :
    Function.Injective (atTest m U) := by
  haveI : Mono (m.hom.app (op U)) :=
    inferInstanceAs (Mono ((sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{0} ⋙ (evaluation _ _).obj (op U)).map m))
  exact (AddCommGrpCat.mono_iff_injective _).mp inferInstance

theorem exact_at (A : Ab X) (U : X.Etale) (x : Sec (mid A) U)
    (hx : atTest (proj A) U x = 0) : ∃ a : Sec A U, atTest (Injective.ι A) U a = x := by
  let F := sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{0} ⋙ (evaluation _ _).obj (op U)
  have he := (exact_row A).exact.map_of_mono_of_preservesKernel F (exact_row A).mono_f inferInstance
  exact (ShortComplex.ab_exact_iff _).mp he x hx

theorem proj_zero (A : Ab X) (U : X.Etale) (a : Sec A U) :
    atTest (proj A) U (atTest (Injective.ι A) U a) = 0 := by
  let F := sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{0} ⋙ (evaluation _ _).obj (op U)
  have he := (row A).map F |>.zero
  exact ConcreteCategory.congr_hom he a

abbrev step (A : Ab X) := proj A ≫ Injective.ι (nextObj A)

theorem step_apply (A : Ab X) (U : X.Etale) (a : Sec (mid A) U) :
    atTest (step A) U a = atTest (Injective.ι (nextObj A)) U (atTest (proj A) U a) := rfl

abbrev unitZ (U : X.Etale) : Sec (integers X) U :=
  (toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj Z)).app (op U)
    (ULift.up (1 : ℤ))

abbrev value (a : integers X ⟶ A) (U : X.Etale) := atTest a U (unitZ U)

theorem res_value (a : integers X ⟶ A) (i : U ⟶ V) :
    res A i (value a V) = value a U := by
  rw [value,← natural]
  exact congrArg (atTest a U)
    (NatTrans.naturality_apply
      (toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj Z)) i.op
      (ULift.up (1 : ℤ))).symm

def sections (A : Ab X) :
    (integers X ⟶ A) ≃+ Sec A (Brauer.topTest X) :=
  ((constantSheafAdj X.smallEtaleTopology _ (Brauer.terminalTest X)).homAddEquiv Z A).trans
    (AddCommGrpCat.uliftZMultiplesAddEquiv _)

theorem sections_apply (a : integers X ⟶ A) :
    sections A a = value a (Brauer.topTest X) := by rfl

theorem class_eq_of_lift {a b : integers X ⟶ nextObj (nextObj A)}
    (x : Sec (mid (nextObj A)) (Brauer.topTest X))
    (h : atTest (proj (nextObj A)) _ x =
      value a (Brauer.topTest X) - value b (Brauer.topTest X)) :
    classOf.{0} a = classOf.{0} b := by
  obtain ⟨y,rfl⟩ := (sections _).surjective x
  apply class_eq y
  apply (sections _).injective
  rw [map_sub]
  exact h

end
end ConjectureE.SheafLift
