import ConjectureE.ComparisonTheory.TopPullTest

/-! # Naturality of all positive-degree test classes -/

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
local notation "μ" => KummerSequence.rootsOfUnity
variable {X Y S T : Scheme.{0}} {n r : ℕ}

variable {U : X.Etale} {V : Y.Etale} {f : Y ⟶ X}
    {A A' : Ab X} {B B' : Ab Y}
    {i : V.left ⟶ U.left} (e : i ≫ U.hom = V.hom ≫ f)
    (u : (etaleInverseImage f).obj A ⟶ B)

def stageMap {A : Ab X} {B : Ab Y} (u : (etaleInverseImage f).obj A ⟶ B) : (r : ℕ) → (etaleInverseImage f).obj (nextObj^[r] A) ⟶ nextObj^[r] B
  | 0 => u
  | r+1 => stageMap (mapNext _ u) r

theorem pull_slice (r : ℕ) (x : Sec (nextObj (nextObj^[r] A)) U) :
    pullClass i (onPull e u) (sliceClass U A r x) =
      sliceClass V B r (pull f (mapNext _ (stageMap u r)) i e x) := by
  induction r generalizing A B with
  | zero =>
    rw [sliceClass,sliceClass]
    refine (boundary_pull i (testRow_exact U A) (testRow_exact V B)
      (onRows e u) _).trans ?_
    change (pullClass i (onPull e (mapNext _ u)) _).comp _ _ = _
    rw [pullClass_zero,onPull_global]
    rfl
  | succ r ih =>
    rw [sliceClass,sliceClass]
    refine (boundary_pull i (testRow_exact U A) (testRow_exact V B)
      (onRows e u) _).trans ?_
    change (pullClass i (onPull e (mapNext _ u)) _).comp _ _ = _
    rw [ih]
    rfl

theorem onRoots (n : ℕ) :
    (etaleInverseImage i).map (sliceRoots U n) ≫ inverseImageRoots i n =
      onPull e (inverseImageRoots f n) ≫ sliceRoots V n := by
  apply ((etaleAdj i).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left,Adjunction.homEquiv_naturality_right,
    onPull,Equiv.apply_symm_apply]
  apply sec_ext
  intro D x
  change atTest (direct i n) D (atTest (sliceRoots U n) D x) =
    atTest (sliceRoots V n) (changed i D) (onTest e (inverseImageRoots f n) D x)
  apply rootUnit_injective n (changed i D)
  rw [direct_test,usual,rootUnit_pull,sliceRoots_unit,sliceRoots_unit]
  exact (rootUnit_pull n f (T := (ambient U).obj D) (V := (ambient V).obj (changed i D))
    (projTest i D) (test_square e D) x).symm

theorem pull_local (n r : ℕ) (x : Sec (nextObj (nextObj^[r] (μ X n))) U) :
    rootsPullback i n (r+1) (localClass U n r x) =
      localClass V n r (pull f (mapNext _ (stageMap (inverseImageRoots f n) r)) i e x) := by
  refine (pullClass_post i _ _ _ _ (onRoots e n) _).trans ?_
  rw [pull_slice]

end
end ConjectureE.ComparisonTheory.MayerVietoris
