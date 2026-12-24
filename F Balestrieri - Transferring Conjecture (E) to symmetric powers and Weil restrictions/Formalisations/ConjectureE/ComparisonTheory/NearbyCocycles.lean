import ConjectureE.ComparisonTheory.NearbySliceRoots

/-! # Supported representatives for Kummer classes on étale tests -/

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
variable {U V W : X.Etale} {A : Ab X}

theorem sliceGlobal_surjective (U : X.Etale) (A : Ab X) :
    Function.Surjective (sliceGlobal U A) := by
  intro z
  let V := Brauer.topTest U.left
  let y : Sec A ((ambient U).obj V) := value z V
  refine ⟨res _ (fromTest U) y,(sections _).injective ?_⟩
  rw [sections_apply,sliceGlobal_apply,res_comp,show inTest U ≫ fromTest U = 𝟙 _ from
    MorphismProperty.Over.Hom.ext (Category.id_comp _),res_id]
  rfl

theorem sliceClass_surjective (U : X.Etale) (A : Ab X) (r : ℕ) :
    Function.Surjective (sliceClass U A r) := by
  induction r generalizing A with
  | zero =>
    intro x
    haveI : Injective (testRow U A).X₂ := onSlice_injective U (mid A)
    obtain ⟨y,hy⟩ := Ext.covariant_sequence_exact₁ _ (testRow_exact U A) x
      (Ext.eq_zero_of_injective _) (n₀ := 0) rfl
    obtain ⟨b,rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    obtain ⟨z,rfl⟩ := sliceGlobal_surjective U (nextObj A) b
    exact ⟨z,hy⟩
  | succ r ih =>
    intro x
    haveI : Injective (testRow U A).X₂ := onSlice_injective U (mid A)
    obtain ⟨y,hy⟩ := Ext.covariant_sequence_exact₁ _ (testRow_exact U A) x
      (Ext.eq_zero_of_injective _) (n₀ := r+1) rfl
    obtain ⟨z,rfl⟩ := ih (nextObj A) y
    exact ⟨z,hy⟩

theorem localClass_surjective (U : X.Etale) (n r : ℕ) :
    Function.Surjective (localClass U n r) := by
  intro x
  obtain ⟨y,hy⟩ := sliceClass_surjective U (μ X n) r (extPost x (inv (sliceRoots U n)))
  exact ⟨y,by rw [localClass,hy,post_post,IsIso.inv_hom_id,extPost,Ext.comp_mk₀_id]⟩

theorem sliceGlobal_add (x y : Sec A U) :
    sliceGlobal U A (x + y) = sliceGlobal U A x + sliceGlobal U A y := by
  apply (sections _).injective
  rw [map_add,sections_apply,sections_apply,sections_apply,sliceGlobal_apply,
    sliceGlobal_apply,sliceGlobal_apply,map_add]

theorem sliceGlobal_proj (x : Sec (mid A) U) :
    sliceGlobal U (nextObj A) (atTest (proj A) _ x) = sliceGlobal U (mid A) x ≫ (testRow U A).g := by
  apply (sections _).injective
  rw [sections_apply,sliceGlobal_apply]
  change res _ _ (atTest (proj A) U x) = atTest (proj A) _
    (value (sliceGlobal U (mid A) x) (Brauer.topTest U.left))
  rw [sliceGlobal_apply,natural]

theorem sliceClass_add_boundary (U : X.Etale) (A : Ab X) (r : ℕ)
    (x : Sec (nextObj (nextObj^[r] A)) U) (u : Sec (mid (nextObj^[r] A)) U) :
    sliceClass U A r (x + atTest (proj _) U u) = sliceClass U A r x := by
  induction r generalizing A with
  | zero =>
    have hz : (Ext.mk₀.{0} (testRow U A).g).comp (testRow_exact U A).extClass (zero_add 1) = 0 :=
      (testRow_exact U A).comp_extClass
    change Sec (nextObj A) U at x
    change Sec (mid A) U at u
    change (Ext.mk₀.{0} (sliceGlobal U (nextObj A) (x + atTest (proj A) U u))).comp
      (testRow_exact U A).extClass rfl = (Ext.mk₀.{0} (sliceGlobal U (nextObj A) x)).comp
        (testRow_exact U A).extClass rfl
    rw [sliceGlobal_add,sliceGlobal_proj,Ext.mk₀_add,Ext.add_comp,
      ← Ext.mk₀_comp_mk₀,Ext.comp_assoc_of_second_deg_zero,hz,Ext.comp_zero,add_zero]
  | succ r ih =>
    rw [sliceClass,sliceClass]
    exact congrArg (fun z => z.comp (testRow_exact U A).extClass rfl)
      (ih (nextObj A) x u)

theorem sliceClass_at_zero (U : X.Etale) (A : Ab X) (r : ℕ) :
    sliceClass U A r 0 = 0 := by
  induction r generalizing A with
  | zero =>
    have h : sliceGlobal U (nextObj A) 0 = 0 := by
      have he := sliceGlobal_add (A := nextObj A) (U := U) 0 0
      rw [add_zero] at he
      exact add_left_cancel (he.symm.trans (add_zero _).symm)
    rw [sliceClass,h,Ext.mk₀_zero,Ext.zero_comp]
  | succ r ih =>
    rw [sliceClass,ih,Ext.zero_comp]

theorem localClass_at_zero (U : X.Etale) (n r : ℕ) :
    localClass U n r 0 = 0 := by
  rw [localClass,sliceClass_at_zero,extPost,Ext.zero_comp]

end
end ConjectureE.SheafLift.LowDegree.Nearby
