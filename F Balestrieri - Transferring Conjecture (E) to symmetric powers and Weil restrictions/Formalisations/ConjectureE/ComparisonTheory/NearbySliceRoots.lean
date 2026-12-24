import ConjectureE.ComparisonTheory.NearbySliceMaps

/-! # A local vanishing criterion for Kummer comparison -/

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
local notation "μ" => KummerSequence.rootsOfUnity
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

open SliceTest GeometricCohomology.Jet.Analytification.Comparison
variable {U V W : X.Etale}

abbrev sliceRoots (U : X.Etale) (n : ℕ) :
    (onSlice U).obj (μ X n) ⟶ μ U.left n := onSliceMap U (inverseImageRoots U.hom n)

instance sliceRoots_iso (U : X.Etale) (n : ℕ) : IsIso (sliceRoots U n) :=
  iso_of_local_bijective _ (fun D t => ⟨D,𝟙 _,⟨t,rfl⟩,compatible_roots U n _ (SliceTest.arrow U D)⟩)

theorem sliceRoots_unit (U : X.Etale) (n : ℕ) (D : U.left.Etale)
    (x : Sec (μ X n) ((ambient U).obj D)) :
    rootUnit n (atTest (sliceRoots U n) D x) = rootUnit n x := by
  refine (rootUnit_pull n U.hom (V := D) (T := (ambient U).obj D) (𝟙 D.left) (Category.id_comp _) x).trans ?_
  simp

abbrev localClass (U : X.Etale) (n r : ℕ) (x : Sec (nextObj (nextObj^[r] (μ X n))) U) :
    H U.left n (r+1) :=
  extPost (sliceClass U (μ X n) r x) (sliceRoots U n)

theorem localClass_zero (x : Sec (nextObj (nextObj^[r] (μ X n))) U)
    (h : localClass U n r x = 0) :
    ∃ y : Sec (mid (nextObj^[r] (μ X n))) U, atTest (proj _) _ y = x := by
  apply sliceClass_zero
  have he := congrArg (fun z => extPost z (inv (sliceRoots U n))) h
  dsimp only [localClass] at he
  rwa [post_post,IsIso.hom_inv_id,extPost,Ext.comp_mk₀_id,extPost,Ext.zero_comp] at he

end
end ConjectureE.SheafLift.LowDegree.Nearby
