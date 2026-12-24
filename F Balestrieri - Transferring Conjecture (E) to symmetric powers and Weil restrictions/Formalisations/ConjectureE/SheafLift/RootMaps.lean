import ConjectureE.SheafLift.ChainComparison
import ConjectureEGeometry.ArithmeticLefschetz

/-! # The root-of-unity resolution on étale tests -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence
namespace ConjectureE.SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {X Y Z' : Scheme.{0}} {T U : X.Etale} {V W : Y.Etale} {S : Z'.Etale}
    (n : ℕ) (p : Y ⟶ X)

abbrev rootsMap (i : V.left ⟶ T.left) (hi : i ≫ T.hom = V.hom ≫ p) :=
  ChainMap.fromPull p (inverseImageRoots p n) i hi

theorem rootsSquare (i : V.left ⟶ T.left) (hi : i ≫ T.hom = V.hom ≫ p)
    (j : W.left ⟶ U.left) (hj : j ≫ U.hom = W.hom ≫ p)
    (a : T ⟶ U) (b : V ⟶ W) (e : i ≫ a.left = b.left ≫ j) :
    (rootsMap n p i hi).Square (rootsMap n p j hj) a b :=
  ChainMap.square p _ i hi j hj a b e

abbrev rootsGlobal : ChainMap (rootsOfUnity X n) (Brauer.topTest X)
    (rootsOfUnity Y n) (Brauer.topTest Y) :=
  rootsMap n p p ((Category.comp_id _).trans (Category.id_comp _).symm)

attribute [local instance] inverse_additive inverse_left

abbrev rootsSecond := mapNext (etaleInverseImage p) (mapNext (etaleInverseImage p) (inverseImageRoots p n))

theorem roots_class (a : integers X ⟶ two (rootsOfUnity X n)) :
    rootsPullback p n 2 (classOf.{0} a) = classOf.{0} (pullGlobal p (rootsSecond n p) a) := by
  change extPost (extPre ((inverseImageConstant p).inv.app Z)
    ((classOf.{0} a).mapExactFunctor (etaleInverseImage p))) (inverseImageRoots p n) = _
  rw [← pre_post,class_map,class_pre]

theorem roots_cohom (x : global (two (rootsOfUnity X n))) :
    cohom _ ((rootsGlobal n p).second x) = rootsPullback p n 2 (cohom _ x) := by
  obtain ⟨a,rfl⟩ := (sections _).surjective x
  rw [sections_apply,cohom_value,roots_class]
  have e : (rootsGlobal n p).second (value a _) = value (pullGlobal p (rootsSecond n p) a) _ :=
    pull_value p (rootsSecond n p) a (V := Brauer.topTest Y) (U := Brauer.topTest X)
      p ((Category.comp_id _).trans (Category.id_comp _).symm)
  rw [e,cohom_value]

theorem root_units (i : V.left ⟶ T.left) (hi : i ≫ T.hom = V.hom ≫ p)
    (x : Sec (rootsOfUnity X n) T) :
    atTest (kummerInclusion Y n) V ((rootsMap n p i hi).coeff x) =
      pull p (inverseImageUnits p) i hi (atTest (kummerInclusion X n) T x) :=
  (pull_map p (inverseImageRoots p n) _ _ _ (inverseImageRoots_inclusion p n).symm i hi x).symm

theorem unit_image (T : X.Etale) (x : Sec (multiplicativeGroup X) T) :
    ∃ u, x = unitSection X T u :=
  ⟨_,(((unitsSheafIso X).app (op T)).addCommGroupIsoToAddEquiv.apply_symm_apply x).symm⟩

theorem root_comp (q : Z' ⟶ Y)
    (i : V.left ⟶ T.left) (hi : i ≫ T.hom = V.hom ≫ p)
    (j : S.left ⟶ V.left) (hj : j ≫ V.hom = S.hom ≫ q)
    (hji : (j ≫ i) ≫ T.hom = S.hom ≫ q ≫ p)
    (x : Sec (rootsOfUnity X n) T) :
    (rootsMap n q j hj).coeff ((rootsMap n p i hi).coeff x) =
      (rootsMap n (q ≫ p) (j ≫ i) hji).coeff x := by
  apply atTest_injective (kummerInclusion Z' n) S
  rw [root_units,root_units,root_units]
  obtain ⟨u,hu⟩ := unit_image _ (atTest (kummerInclusion X n) T x)
  rw [hu,pull_units,pull_units,pull_units,Scheme.Hom.comp_appTop]
  rfl

end
end ConjectureE.SheafLift
