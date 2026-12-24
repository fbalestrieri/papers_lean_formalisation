import ConjectureE.ComparisonTheory.NearbySlice
import ConjectureE.ComparisonTheory.ComparisonPullShift

/-! # Restriction of cocycles on étale tests -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.LowDegree.Nearby
open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

open SliceTest GeometricCohomology.Jet.Analytification.Comparison
variable {U V W : X.Etale} (i : V ⟶ U) (A : Ab X)

def sliceProj (D : U.left.Etale) :
    (ambient V).obj (changed i.left D) ⟶ (ambient U).obj D :=
  MorphismProperty.Over.homMk (projTest i.left D) (by
    change projTest i.left D ≫ D.hom ≫ U.hom = (changed i.left D).hom ≫ V.hom
    rw [← Category.assoc,projTest_w,Category.assoc,MorphismProperty.Over.w])

def sliceDirect : (onSlice U).obj A ⟶ (etaleDirectImage i.left).obj ((onSlice V).obj A) where
  hom := { app := fun D => AddCommGrpCat.ofHom (res A (sliceProj i D.unop))
           naturality := fun D E f => by
             apply AddCommGrpCat.ext
             intro x
             change res A _ (res A ((ambient U).map f.unop) x) =
               res A ((ambient V).map (changeMap i.left f.unop)) (res A _ x)
             rw [res_comp,res_comp,show sliceProj i E.unop ≫ (ambient U).map f.unop =
               (ambient V).map (changeMap i.left f.unop) ≫ sliceProj i D.unop from
                 MorphismProperty.Over.Hom.ext (etaleBaseChange_square i.left f.unop).w] }

def slicePull : (etaleInverseImage i.left).obj ((onSlice U).obj A) ⟶ (onSlice V).obj A :=
  ((etaleAdj i.left).homEquiv _ _).symm (sliceDirect i A)

theorem slicePull_natural {B : Ab X} (f : A ⟶ B) :
    (etaleInverseImage i.left).map ((onSlice U).map f) ≫ slicePull i B =
      slicePull i A ≫ (onSlice V).map f := by
  apply ((etaleAdj i.left).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left,Adjunction.homEquiv_naturality_right,
    slicePull,slicePull,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact sec_ext fun D x => (natural f (sliceProj i D) x).symm

def sliceRows : (testRow U A).map (etaleInverseImage i.left) ⟶ testRow V A where
  τ₁ := slicePull i A
  τ₂ := slicePull i (mid A)
  τ₃ := slicePull i (nextObj A)
  comm₁₂ := (slicePull_natural i A _).symm
  comm₂₃ := (slicePull_natural i (mid A) _).symm

theorem slicePull_global (x : Sec A U) :
    pullGlobal i.left (slicePull i A) (sliceGlobal U A x) =
      sliceGlobal V A (res A i x) := by
  let T := Brauer.topTest U.left
  let D := Brauer.topTest V.left
  let e : i.left ≫ T.hom = D.hom ≫ i.left := (Category.comp_id _).trans (Category.id_comp _).symm
  let a := toChanged i.left (U := T) (V := D) i.left e
  apply (sections _).injective
  rw [sections_apply,sections_apply,← pull_value (U := T) (V := D) _ _ _ i.left e,
    sliceGlobal_apply,sliceGlobal_apply,pull,slicePull,Equiv.apply_symm_apply]
  change res A ((ambient V).map a) (res A (sliceProj i T) (res A (inTest U) x)) =
    res A (inTest V) (res A i x)
  rw [res_comp,res_comp,res_comp]
  congr 2
  apply MorphismProperty.Over.Hom.ext
  change (a.left ≫ projTest i.left T) ≫ 𝟙 _ = 𝟙 _ ≫ i.left
  rw [Category.comp_id,Category.id_comp]
  exact toChanged_fst ..

theorem sliceClass_restrict (r : ℕ) (x : Sec (nextObj (nextObj^[r] A)) U) :
    pullClass i.left (slicePull i A) (sliceClass U A r x) =
      sliceClass V A r (res _ i x) := by
  induction r generalizing A with
  | zero =>
    rw [sliceClass,sliceClass]
    refine (boundary_pull i.left (testRow_exact U A) (testRow_exact V A)
      (sliceRows i A) _).trans ?_
    change (pullClass i.left (slicePull i (nextObj A)) _).comp _ _ = _
    rw [pullClass_zero,slicePull_global]
    rfl
  | succ r ih =>
    rw [sliceClass,sliceClass]
    refine (boundary_pull i.left (testRow_exact U A) (testRow_exact V A)
      (sliceRows i A) _).trans ?_
    change (pullClass i.left (slicePull i (nextObj A)) _).comp _ _ = _
    rw [ih]
    rfl

end
end ConjectureE.SheafLift.LowDegree.Nearby
