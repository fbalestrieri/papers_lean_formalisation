import ConjectureE.SheafLift.EtaleResolution

/-! # Evaluation of degree-two representatives on étale tests -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 320000
set_option maxRecDepth 3500

variable {X Y : Scheme.{0}} (f : X ⟶ Y)

local instance inverse_additive : (etaleInverseImage f).Additive :=
  Functor.additive_of_preserves_binary_products _
local instance inverse_left : (etaleInverseImage f).IsLeftAdjoint := (etaleAdj f).isLeftAdjoint

abbrev pullGlobal {A : Ab Y} {B : Ab X} (u : (etaleInverseImage f).obj A ⟶ B)
    (a : integers Y ⟶ A) : integers X ⟶ B :=
  (inverseImageConstant f).inv.app Z ≫ (etaleInverseImage f).map a ≫ u

abbrev representative (a : integers Y ⟶ nextObj (nextObj (multiplicativeGroup Y))) :=
  pullGlobal f (mapNext (etaleInverseImage f) (mapNext (etaleInverseImage f) (inverseImageUnits f))) a

theorem pull_class (a : integers Y ⟶ nextObj (nextObj (multiplicativeGroup Y))) :
    cohomologicalPullback f 2 (classOf.{0} a) = classOf.{0} (representative f a) := by
  change extPost (extPre ((inverseImageConstant f).inv.app Z)
    ((classOf.{0} a).mapExactFunctor (etaleInverseImage f))) (inverseImageUnits f) = _
  rw [← pre_post,class_map,class_pre]

variable {U U' : Y.Etale} {V V' : X.Etale}

def toChanged (i : V.left ⟶ U.left) (hi : i ≫ U.hom = V.hom ≫ f) :
    V ⟶ (etaleBaseChange f).obj U :=
  MorphismProperty.Over.homMk (pullback.lift _ _ hi) (pullback.lift_snd _ _ hi)

theorem toChanged_natural (i : V.left ⟶ U.left) (hi : i ≫ U.hom = V.hom ≫ f)
    (j : V'.left ⟶ U'.left) (hj : j ≫ U'.hom = V'.hom ≫ f)
    (a : U ⟶ U') (b : V ⟶ V') (h : i ≫ a.left = b.left ≫ j) :
    toChanged f i hi ≫ (etaleBaseChange f).map a = b ≫ toChanged f j hj := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · change (pullback.lift _ _ hi ≫ ((etaleBaseChange f).map a).left) ≫ pullback.fst _ _ =
      (b.left ≫ pullback.lift _ _ hj) ≫ pullback.fst _ _
    rw [Category.assoc,← (etaleBaseChange_square f a).w,pullback.lift_fst_assoc,
      Category.assoc,pullback.lift_fst,h]
  · exact (MorphismProperty.Over.w (toChanged f i hi ≫ (etaleBaseChange f).map a)).trans
      (MorphismProperty.Over.w (b ≫ toChanged f j hj)).symm

variable {A A' : Ab Y} {B B' : Ab X} (u : (etaleInverseImage f).obj A ⟶ B)

/-- Evaluation of a coefficient map on compatible tests. -/
def pull (i : V.left ⟶ U.left) (hi : i ≫ U.hom = V.hom ≫ f) : Sec A U →+ Sec B V :=
  (res B (toChanged f i hi)).comp
    (atTest ((etaleAdj f).homEquiv _ _ u) U)

theorem pull_nat (i : V.left ⟶ U.left) (hi : i ≫ U.hom = V.hom ≫ f)
    (j : V'.left ⟶ U'.left) (hj : j ≫ U'.hom = V'.hom ≫ f)
    (a : U ⟶ U') (b : V ⟶ V') (h : i ≫ a.left = b.left ≫ j) (x : Sec A U') :
    pull f u i hi (res A a x) = res B b (pull f u j hj x) := by
  simp only [pull,AddMonoidHom.comp_apply]
  refine (congrArg (res B (toChanged f i hi)) (natural ((etaleAdj f).homEquiv A B u) a x)).trans ?_
  change res B (toChanged f i hi) (res B ((etaleBaseChange f).map a) (atTest ((etaleAdj f).homEquiv A B u) U' x)) = _
  rw [res_comp,res_comp,toChanged_natural f i hi j hj a b h]
  rfl

theorem pull_map (u' : (etaleInverseImage f).obj A' ⟶ B') (a : A ⟶ A') (b : B ⟶ B')
    (h : (etaleInverseImage f).map a ≫ u' = u ≫ b)
    (i : V.left ⟶ U.left) (hi : i ≫ U.hom = V.hom ≫ f) (x : Sec A U) :
    pull f u' i hi (atTest a U x) = atTest b V (pull f u i hi x) := by
  have he := congrArg ((etaleAdj f).homEquiv _ _) h
  rw [Adjunction.homEquiv_naturality_left,Adjunction.homEquiv_naturality_right] at he
  rw [pull,pull,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,natural]
  exact congrArg (res B' (toChanged f i hi))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun m => m.hom) he) (op U)) x)

theorem pull_Z (i : V.left ⟶ U.left) (hi : i ≫ U.hom = V.hom ≫ f) :
    pull f ((inverseImageConstant f).hom.app Z) i hi (unitZ U) = unitZ V := by
  let c (T : Scheme.{0}) := (Functor.const T.Etaleᵒᵖ).obj Z
  have he : (toSheafify _ (c Y)).app (op U) ≫ (constantDiagonal f Z).hom.app (op U) =
      (toSheafify _ (c X)).app (op ((etaleBaseChange f).obj U)) := by
    rw [constantDiagonal,transpose_inverseImageConstant]
    exact (coefficientToDirect_app f (P:=c Y) (Q:=c X) (𝟙 _) (op U)).trans (Category.id_comp _)
  have e := ConcreteCategory.congr_hom he (ULift.up (1:ℤ))
  exact (congrArg (res (integers X) (toChanged f i hi)) e).trans
    (NatTrans.naturality_apply (toSheafify _ (c X)) (toChanged f i hi).op (ULift.up (1:ℤ))).symm

theorem pull_value (a : integers Y ⟶ A) (i : V.left ⟶ U.left) (hi : i ≫ U.hom = V.hom ≫ f) :
    pull f u i hi (value a U) = value (pullGlobal f u a) V := by
  rw [value,pull_map f ((inverseImageConstant f).hom.app Z) u a (pullGlobal f u a)
    (by simp [pullGlobal]),pull_Z]

theorem pull_units (i : V.left ⟶ U.left) (hi : i ≫ U.hom = V.hom ≫ f) (x : Γ(U.left, ⊤)ˣ) :
    pull f (inverseImageUnits f) i hi (unitSection Y U x) =
      unitSection X V (Units.map i.appTop.hom.toMonoidHom x) := by
  have he : (etaleAdj f).homEquiv _ _ (inverseImageUnits f) = unitsToDirectImage f :=
    Equiv.apply_symm_apply _ _
  rw [pull,he,AddMonoidHom.comp_apply]
  change (multiplicativeGroup X).obj.map (toChanged f i hi).op
    ((unitsToDirectImage f).hom.app (op U) _) = _
  rw [restriction_unitSection,map_unitSection]
  congr 1
  apply Units.ext
  change ((pullback.lift _ _ hi).appTop.hom.comp (pullback.fst U.hom f).appTop.hom) (x : Γ(U.left, ⊤)) =
    i.appTop.hom _
  rw [← CommRingCat.hom_comp,← Scheme.Hom.comp_appTop,pullback.lift_fst]
  rfl

end
end ConjectureE.SheafLift
