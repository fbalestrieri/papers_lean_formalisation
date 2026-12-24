import ConjectureE.DivisionTheory.DescentClasses
import ConjectureE.GeometricCohomology.LineOnTest

/-! # Line classes represented on étale tests -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.DivisionTheory.Division
open Hypersurface Infinitesimal ProjectiveSpace SheafLift
open ConjectureEGeometry.AuxiliaryProduct ConjectureEGeometry.AffineCover
open CategoryTheory.Abelian Opposite
open scoped Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500

variable {X Y S : Scheme.{0}} {R A : Type} [CommRing R] [CommRing A]
    {k E F : Type} [Field k] [Field E] [Field F] {m n r : ℕ}
local notation "pt" K:arg => Spec (CommRingCat.of K)

open SheafLift.RootTrace SheafLift.LowDegree SheafLift.LowDegree.Nearby SheafLift.SliceTest
open GeometricCohomology.Jet.Analytification.Comparison
attribute [local instance] direct_right direct_additive inverse_additive inverse_left
local notation "G" => multiplicativeGroup
variable {U V : X.Etale}

abbrev unitSlice (U : X.Etale) : (onSlice U).obj (G X) ⟶ G U.left :=
  onSliceMap U (inverseImageUnits U.hom)

instance unitSlice_iso (U : X.Etale) : IsIso (unitSlice U) :=
  iso_of_local_bijective _
    (fun V t => ⟨V,𝟙 _,⟨t,rfl⟩,compatible_group U _ (SliceTest.arrow U V)⟩)

theorem unitSlice_eval (U : X.Etale) (D : U.left.Etale)
    (u : Γ(D.left,⊤)ˣ) :
    atTest (unitSlice U) D (unitSection X ((ambient U).obj D) u) = unitSection U.left D u := by
  refine (pull_units (U := (ambient U).obj D) (V := D) U.hom (𝟙 D.left)
    (Category.id_comp _) u).trans ?_
  apply congrArg (unitSection U.left D)
  apply Units.ext
  change (Scheme.Hom.appTop (𝟙 D.left)).hom _ = _
  simp

theorem unitSlice_natural (i : V ⟶ U) :
    (etaleInverseImage i.left).map (unitSlice U) ≫ inverseImageUnits i.left =
      slicePull i (G X) ≫ unitSlice V := by
  apply ((etaleAdj i.left).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left,Adjunction.homEquiv_naturality_right,
    slicePull,Equiv.apply_symm_apply]
  apply sec_ext
  intro D x
  obtain ⟨u,rfl⟩ := unit_image ((ambient U).obj D) x
  have he : (etaleAdj i.left).homEquiv _ _ (inverseImageUnits i.left) =
      unitsToDirectImage i.left := Equiv.apply_symm_apply _ _
  rw [he]
  change (unitsToDirectImage i.left).hom.app (op D)
      (atTest (unitSlice U) D (unitSection X ((ambient U).obj D) u)) =
    atTest (unitSlice V) (changed i.left D)
      ((G X).obj.map (sliceProj i D).op (unitSection X ((ambient U).obj D) u))
  rw [unitSlice_eval,restriction_unitSection,map_unitSection,unitSlice_eval]
  rfl

def lineTest (U : X.Etale) : Sec (nextObj (G X)) U →+ Pic.H U.left where
  toFun x := extPost (sliceClass U (G X) 0 x) (unitSlice U)
  map_zero' := by rw [sliceClass_at_zero,extPost,Ext.zero_comp]
  map_add' x y := by
    rw [sliceClass,sliceGlobal_add,Ext.mk₀_add,Ext.add_comp]
    exact Ext.add_comp _ _ _ _

theorem lineTest_surjective (U : X.Etale) : Function.Surjective (lineTest U) := by
  intro x
  obtain ⟨y,hy⟩ := sliceClass_surjective U (G X) 0 (extPost x (inv (unitSlice U)))
  refine ⟨y,?_⟩
  change extPost (sliceClass U (G X) 0 y) _ = _
  rw [hy,post_post,IsIso.inv_hom_id,extPost,Ext.comp_mk₀_id]

theorem lineTest_restrict (i : V ⟶ U) (x : Sec (nextObj (G X)) U) :
    cohomologicalPullback i.left 1 (lineTest U x) = lineTest V (res _ i x) := by
  refine (pullClass_post i.left _ _ _ _ (unitSlice_natural i) (sliceClass U (G X) 0 x)).trans ?_
  rw [sliceClass_restrict]
  rfl

theorem lineTest_zero (x : Sec (nextObj (G X)) U) :
    lineTest U x = 0 ↔ ∃ z, atTest (SheafLift.proj (G X)) U z = x := by
  constructor
  · intro h
    apply sliceClass_zero U (G X) 0
    have e := congrArg (fun z => extPost z (inv (unitSlice U))) h
    change extPost (extPost (sliceClass U (G X) 0 x) _) _ = extPost 0 (inv (unitSlice U)) at e
    rwa [post_post,IsIso.hom_inv_id,extPost,Ext.comp_mk₀_id,extPost,Ext.zero_comp] at e
  rintro ⟨z,rfl⟩
  have h := sliceClass_add_boundary U (G X) 0 0 z
  rw [zero_add (atTest (SheafLift.proj (nextObj^[0] (G X))) U z),sliceClass_at_zero] at h
  change extPost (sliceClass U (G X) 0 (atTest (SheafLift.proj (nextObj^[0] (G X))) U z)) _ = 0
  rw [h,extPost,Ext.zero_comp]

end
end ConjectureE.DivisionTheory.Division
