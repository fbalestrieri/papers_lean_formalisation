import ConjectureE.SheafLift.SmoothLocalSections

/-! # Integral affine neighbourhoods with sections -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.LowDegree
open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable {k : Type} [Field k] [CharZero k] (p : Y ⟶ space k) [Smooth p]

include p in
theorem section_near (f : X ⟶ Y) [Smooth f] (y : Y) (hy : y ∈ Set.range f) :
    ∃ (V : Scheme.{0}) (j : V ⟶ Y), Etale j ∧ y ∈ Set.range j ∧
      ∃ s : V ⟶ X, s ≫ f = j := by
  obtain ⟨x,rfl⟩ := hy
  obtain ⟨B,hB,i,hi,t,ht⟩ := integral_chart p (f x)
  letI : Algebra k B := (Spec.preimage (i ≫ p)).hom.toAlgebra
  obtain ⟨w,_,hw⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback f i)
    x t ht.symm
  obtain ⟨V,l,he,z,hz⟩ := smooth_affine_section (k := k) (pullback.snd f i) w
  refine ⟨V,(l ≫ pullback.snd f i) ≫ i,inferInstance,⟨z,?_⟩,l ≫ pullback.fst f i,?_⟩
  · rw [Scheme.Hom.comp_apply,hz,hw,ht]
  · rw [Category.assoc,pullback.condition,Category.assoc]

include p in
theorem refine_section {U : Y.Etale} (f : X ⟶ U.left) [Smooth f] [Surjective f] (x : U.left) :
    ∃ (V : Y.Etale) (i : V ⟶ U), x ∈ Set.range i.left ∧ IsIntegral V.left ∧ IsAffine V.left ∧
      ∃ s : V.left ⟶ X, s ≫ f = i.left := by
  haveI := U.prop
  obtain ⟨T,j,hj,⟨a,ha⟩,s,hs⟩ := section_near (U.hom ≫ p) f x (f.surjective x)
  obtain ⟨B,hB,l,_,b,hb⟩ := integral_chart (j ≫ U.hom ≫ p) a
  let V : Y.Etale := MorphismProperty.Over.mk ⊤ ((l ≫ j) ≫ U.hom)
    (inferInstance : Etale ((l ≫ j) ≫ U.hom))
  exact ⟨V,MorphismProperty.Over.homMk (l ≫ j) rfl,⟨b,(congrArg j hb).trans ha⟩,
    (affine_isIntegral_iff B).mpr hB,inferInstanceAs (IsAffine (Spec B)),l ≫ s,
    (Category.assoc ..).trans (congrArg (l ≫ ·) hs)⟩

end
end ConjectureE.SheafLift.LowDegree
