import ConjectureE.ComparisonTheory.NearbyCocycles

/-! # Base change of cocycles on étale tests -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.ComparisonTheory.MayerVietoris
open SheafLift Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1050000
set_option maxRecDepth 3500

attribute [local instance] inverse_additive inverse_left

open RootTrace SheafLift.LowDegree SheafLift.LowDegree.Nearby SheafLift.SliceTest
open GeometricCohomology.Jet.Analytification.Comparison
attribute [local instance] direct_right direct_additive
variable {X Y S T : Scheme.{0}} {n r : ℕ}

variable {U : X.Etale} {V : Y.Etale} {f : Y ⟶ X}
    {A A' : Ab X} {B B' : Ab Y}
    {i : V.left ⟶ U.left} (e : i ≫ U.hom = V.hom ≫ f)
    (u : (etaleInverseImage f).obj A ⟶ B)

include e in
theorem test_square (D : U.left.Etale) :
    projTest i D ≫ ((ambient U).obj D).hom =
      ((ambient V).obj (changed i D)).hom ≫ f := by
  change projTest i D ≫ D.hom ≫ U.hom = ((changed i D).hom ≫ V.hom) ≫ f
  rw [← Category.assoc,projTest_w,Category.assoc,e,Category.assoc]

abbrev onTest (D : U.left.Etale) :=
  pull f u (U := (ambient U).obj D) (V := (ambient V).obj (changed i D))
    (projTest i D) (test_square e D)

def onDirect : (onSlice U).obj A ⟶ (etaleDirectImage i).obj ((onSlice V).obj B) where
  hom := { app := fun D => AddCommGrpCat.ofHom (onTest e u D.unop)
           naturality := fun D E l => by
             apply AddCommGrpCat.ext
             intro x
             exact pull_nat f u _ (test_square e E.unop) _ (test_square e D.unop)
               ((ambient U).map l.unop) ((ambient V).map (changeMap i l.unop))
               (etaleBaseChange_square i l.unop).w x }

def onPull : (etaleInverseImage i).obj ((onSlice U).obj A) ⟶ (onSlice V).obj B :=
  ((etaleAdj i).homEquiv _ _).symm (onDirect e u)

theorem onPull_natural (u' : (etaleInverseImage f).obj A' ⟶ B')
    (a : A ⟶ A') (b : B ⟶ B') (h : (etaleInverseImage f).map a ≫ u' = u ≫ b) :
    (etaleInverseImage i).map ((onSlice U).map a) ≫ onPull e u' =
      onPull e u ≫ (onSlice V).map b := by
  apply ((etaleAdj i).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left,Adjunction.homEquiv_naturality_right,
    onPull,onPull,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact sec_ext fun D x => pull_map f u u' a b h _ (test_square e D) x

def onRows : (testRow U A).map (etaleInverseImage i) ⟶ testRow V B where
  τ₁ := onPull e u
  τ₂ := onPull e (mapMid _ u)
  τ₃ := onPull e (mapNext _ u)
  comm₁₂ := (onPull_natural e u _ _ _ (mapMid_comm _ u)).symm
  comm₂₃ := (onPull_natural e _ _ _ _ (mapNext_comm _ u)).symm

theorem onPull_global (x : Sec A U) :
    pullGlobal i (onPull e u) (sliceGlobal U A x) =
      sliceGlobal V B (pull f u i e x) := by
  let T := Brauer.topTest U.left
  let D := Brauer.topTest V.left
  let w : i ≫ T.hom = D.hom ≫ i := (Category.comp_id _).trans (Category.id_comp _).symm
  let a := toChanged i (U := T) (V := D) i w
  apply (sections _).injective
  rw [sections_apply,sections_apply,← pull_value (U := T) (V := D) _ _ _ i w,
    sliceGlobal_apply,sliceGlobal_apply,pull,onPull,Equiv.apply_symm_apply]
  change res B ((ambient V).map a) (onTest e u T (res _ (inTest U) x)) =
    res B (inTest V) (pull f u i e x)
  have he : (((ambient V).map a).left) ≫ projTest i T = i := toChanged_fst ..
  have H := pull_nat f u i (show i ≫ ((ambient U).obj T).hom = ((ambient V).obj D).hom ≫ f by
    change i ≫ 𝟙 _ ≫ U.hom = (𝟙 _ ≫ V.hom) ≫ f
    rw [Category.id_comp,Category.id_comp,e]) _ (test_square e T)
    (𝟙 ((ambient U).obj T)) ((ambient V).map a) ((Category.comp_id i).trans he.symm)
    (res A (inTest U) x)
  erw [res_id] at H
  refine H.symm.trans ?_
  exact pull_nat f u _ _ _ e (inTest U) (inTest V)
    ((Category.comp_id _).trans (Category.id_comp _).symm) x

end
end ConjectureE.ComparisonTheory.MayerVietoris
