import ConjectureE.Gabber.AffineProbes

/-! # Lifting sections on a faithfully flat affine refinement -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber
open SheafLift SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {Y W Z : Scheme.{0}} {n r : ℕ}
variable {R S T A B : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B]
namespace Twist
variable {X : Scheme.{0}}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

namespace Probe

variable (U : Probe X) {F F' : SheafLift.Ab X}

theorem lift (φ : F ⟶ F') [Epi φ] (z : Sec F' U.test) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra U.R A) (_ : Algebra.Etale U.R A)
      (_ : Module.FaithfullyFlat U.R A) (y : Sec F (U.refine A).test),
      atTest φ _ y = res F' (U.inc A).site z := by
  haveI : CompactSpace U.test.left := inferInstanceAs (CompactSpace (space U.R))
  obtain ⟨V,u,x,_,_,_,hx⟩ := sheafEpi_singleAffineCover φ (U := U.test) z
  let A := Γ(V.left, ⊤)
  let f := (Spec.preimage (V.left.isoSpec.inv ≫ u.left)).hom
  letI : Algebra U.R A := f.toAlgebra
  have he : spec (algebraMap U.R A) = V.left.isoSpec.inv ≫ u.left := Spec.map_preimage _
  haveI : Etale (spec (algebraMap U.R A)) := by rw [he]; infer_instance
  haveI : Algebra.Etale U.R A := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)
      (φ := CommRingCat.ofHom (algebraMap U.R A))).mp this)
  haveI : Surjective (spec (algebraMap U.R A)) := by rw [he]; infer_instance
  haveI : Module.FaithfullyFlat U.R A :=
    RingHom.faithfullyFlat_algebraMap_iff.mp
      (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr
        ⟨RingHom.flat_algebraMap_iff.mpr inferInstance,(spec (algebraMap U.R A)).surjective⟩)
  have eq : V.left.isoSpec.inv ≫ V.hom = (U.refine A).map := by
    change _ = spec (algebraMap U.R A) ≫ U.test.hom
    rw [he,Category.assoc,MorphismProperty.Over.w]
  let i : (U.refine A).test ⟶ V := MorphismProperty.Over.homMk V.left.isoSpec.inv eq
  have h : (U.inc A).site = i ≫ u := MorphismProperty.Over.Hom.ext he
  refine ⟨A,_,_,_,inferInstance,res F i x,?_⟩
  rw [natural,h,← res_comp]
  exact congrArg (res F' i) hx

theorem lift_step (F : SheafLift.Ab X) (z : Sec (one F) U.test)
    (hz : atTest (last F) _ z = 0) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra U.R A) (_ : Algebra.Etale U.R A)
      (_ : Module.FaithfullyFlat U.R A) (y : Sec (mid F) (U.refine A).test),
      atTest (step F) _ y = res (one F) (U.inc A).site z := by
  obtain ⟨x,hx⟩ := exact_at (nextObj F) U.test z hz
  obtain ⟨A,_,_,_,_,y,hy⟩ := U.lift (proj F) x
  exact ⟨A,_,_,_,inferInstance,y,by rw [step_apply,hy,natural,hx]⟩

end Probe

end Twist

end
end ConjectureE.Gabber
