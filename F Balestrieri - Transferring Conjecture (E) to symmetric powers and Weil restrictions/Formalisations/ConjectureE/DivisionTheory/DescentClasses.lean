import ConjectureE.ComparisonTheory.TopPullLocal

/-! # Kummer H¹ at a finite level and on its geometric fibre -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.DivisionTheory
open SheafLift Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 450000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {X Y : Scheme.{0}} {p : X ⟶ space k} {i : Y ⟶ X}
    {E F : Level k} {n : ℕ}
local notation "μ" => KummerSequence.rootsOfUnity

open SheafLift.LowDegree.Nearby SheafLift.RootTrace ComparisonTheory.MayerVietoris
attribute [local instance] inverse_additive inverse_left
variable {U : X.Etale} {V : Y.Etale}

def first (U : X.Etale) (n : ℕ) : Sec (nextObj (μ X n)) U →+ H U.left n 1 where
  toFun x := localClass U n 0 x
  map_zero' := localClass_at_zero U n 0
  map_add' x y := by
    unfold localClass
    rw [sliceClass,sliceGlobal_add,Ext.mk₀_add,Ext.add_comp]
    exact Ext.add_comp _ _ _ _

theorem first_onto (U : X.Etale) (n : ℕ) :
    Function.Surjective (first U n) := localClass_surjective U n 0

theorem first_zero (x : Sec (nextObj (μ X n)) U) :
    first U n x = 0 ↔ ∃ z, atTest (proj (μ X n)) U z = x := by
  constructor
  · exact localClass_zero (r := 0) x
  rintro ⟨z,rfl⟩
  have h := sliceClass_add_boundary U (μ X n) 0 0 z
  rw [zero_add (atTest (proj (nextObj^[0] (μ X n))) U z),sliceClass_at_zero] at h
  change extPost (sliceClass U (μ X n) 0 (atTest (proj (nextObj^[0] (μ X n))) U z)) (sliceRoots U n) = 0
  rw [h,extPost,Ext.zero_comp]

theorem first_pull (f : Y ⟶ X) (j : V.left ⟶ U.left) (e : j ≫ U.hom = V.hom ≫ f)
    (x : Sec (nextObj (μ X n)) U) :
    first V n (nextRoot n f j e x) = rootsPullback j n 1 (first U n x) :=
  (pull_local e n 0 x).symm

theorem first_global (f : Y ⟶ X) (x : global (nextObj (μ X n))) :
    first (Brauer.topTest Y) n (globalNext n f x) =
      rootsPullback f n 1 (first (Brauer.topTest X) n x) :=
  first_pull (U := Brauer.topTest X) (V := Brauer.topTest Y) f f ((Category.comp_id _).trans (Category.id_comp _).symm) x

end
end ConjectureE.DivisionTheory
