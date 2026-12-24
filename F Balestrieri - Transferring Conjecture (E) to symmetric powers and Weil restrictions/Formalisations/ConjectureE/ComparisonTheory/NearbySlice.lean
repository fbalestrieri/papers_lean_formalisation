import ConjectureE.GeometricCohomology.CocyclesOnTests
import ConjectureE.ComparisonTheory.ComparisonExact

/-! # Cocycles on étale tests in every positive degree -/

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

open SliceTest
variable {U V W : X.Etale} {A B : Ab X}

open GeometricCohomology.Jet.Analytification.Comparison

variable (U A)

abbrev testRow := (row A).map (onSlice U)

theorem slice_epi (a : A ⟶ B) [Epi a] : Epi ((onSlice U).map a) := by
  apply epi_of_locallyOnto
  intro V x t
  obtain ⟨W,i,ht,y,hy⟩ := Restriction.lift_near a (T := (ambient U).obj V) x t
  let j := i ≫ SliceTest.arrow U V
  let l : localTest j ⟶ V := MorphismProperty.Over.homMk i.left rfl
  let d : (ambient U).obj (localTest j) ⟶ W :=
    MorphismProperty.Over.homMk (𝟙 W.left) ((Category.id_comp _).trans (MorphismProperty.Over.w j).symm)
  refine ⟨_,l,ht,res A d y,?_⟩
  change atTest a _ (res A d y) = res B ((ambient U).map l) x
  rw [natural,hy,res_comp,show d ≫ i = (ambient U).map l from
    MorphismProperty.Over.Hom.ext (Category.id_comp _)]

theorem testRow_exact : (testRow U A).ShortExact where
  mono_f := sec_mono (fun V => atTest_injective (Injective.ι A) ((ambient U).obj V))
  exact := sec_exact _ (fun V => atTest_injective (Injective.ι A) ((ambient U).obj V))
    (fun V x h => exact_at A ((ambient U).obj V) x h)
  epi_g := slice_epi U (mid A) (proj A)

abbrev inTest : (ambient U).obj (Brauer.topTest U.left) ⟶ U :=
  SliceTest.arrow U _

abbrev fromTest : U ⟶ (ambient U).obj (Brauer.topTest U.left) :=
  MorphismProperty.Over.homMk (𝟙 U.left) rfl

abbrev sliceGlobal (x : Sec A U) : integers U.left ⟶ (onSlice U).obj A :=
  (sections _).symm (res A (inTest U) x)

theorem sliceGlobal_apply (x : Sec A U) :
    value (sliceGlobal U A x) (Brauer.topTest U.left) = res A (inTest U) x :=
  (sections _).apply_symm_apply _

theorem sliceGlobal_zero (x : Sec (nextObj A) U)
    (h : (Ext.mk₀.{0} (sliceGlobal U _ x)).comp (testRow_exact U A).extClass rfl = 0) :
    ∃ y : Sec (mid A) U, atTest (proj A) _ y = x := by
  obtain ⟨z,hz⟩ := Ext.covariant_sequence_exact₃ _ (testRow_exact U A) _ rfl h
  obtain ⟨y,rfl⟩ := (Ext.mk₀_bijective _ _).2 z
  have he := (Ext.mk₀_bijective.{0} _ _).1 ((Ext.mk₀_comp_mk₀ _ _).symm.trans hz)
  let t := Brauer.topTest U.left
  have e : atTest (proj A) ((ambient U).obj t) (value y t) = res _ (inTest U) x := by
    change value (y ≫ (testRow U A).g) t = _
    rw [he,sliceGlobal_apply]
  refine ⟨res (mid A) (fromTest U) (value y t),?_⟩
  rw [natural,e,res_comp,show fromTest U ≫ inTest U = 𝟙 U from
    MorphismProperty.Over.Hom.ext (Category.id_comp _),res_id]

def sliceClass (A : Ab X) :
    (r : ℕ) → Sec (nextObj (nextObj^[r] A)) U → Sheaf.H.{0} ((onSlice U).obj A) (r+1)
  | 0, x => (Ext.mk₀ (sliceGlobal U (nextObj A) x)).comp (testRow_exact U A).extClass rfl
  | r+1, x => (sliceClass (nextObj A) r x).comp (testRow_exact U A).extClass rfl

theorem sliceClass_zero (r : ℕ) (x : Sec (nextObj (nextObj^[r] A)) U)
    (h : sliceClass U A r x = 0) :
    ∃ y : Sec (mid (nextObj^[r] A)) U, atTest (proj _) _ y = x := by
  induction r generalizing A with
  | zero => exact sliceGlobal_zero U A x h
  | succ r ih =>
    haveI : Injective (testRow U A).X₂ := onSlice_injective U (mid A)
    rw [sliceClass] at h
    obtain ⟨z,hz⟩ := Ext.covariant_sequence_exact₃ _ (testRow_exact U A) _ rfl h
    rw [Ext.eq_zero_of_injective z,Ext.zero_comp] at hz
    exact ih (nextObj A) x hz.symm

end
end ConjectureE.SheafLift.LowDegree.Nearby
