import ConjectureE.SheafLift.TrivialOnTests

/-! # Restriction of Kummer classes to the geometric generic fibre -/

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

open CurveMap ChowFiniteOrder

theorem lift_to_closure {K L : Type} [Field K] [Field L] [IsAlgClosed L]
    (t : space L ⟶ space K) : ∃ w : space L ⟶ space (AlgebraicClosure K),
      w ≫ fieldExtensionMap (AlgebraicClosure K) = t := by
  letI : Algebra K L := (Spec.preimage t).hom.toAlgebra
  let a : AlgebraicClosure K →ₐ[K] L := IsAlgClosed.lift
  refine ⟨spec a.toRingHom,?_⟩
  change spec a.toRingHom ≫ spec (algebraMap K (AlgebraicClosure K)) = t
  rw [spec_comp,show a.toRingHom.comp (algebraMap K (AlgebraicClosure K)) = algebraMap K L from
    a.comp_algebraMap]
  exact Spec.map_preimage t

abbrev geomPoint (Y : Scheme.{0}) [IsIntegral Y] : space (AlgebraicClosure Y.functionField) ⟶ Y :=
  fieldExtensionMap (AlgebraicClosure Y.functionField) ≫ genericMorphism Y

variable [IsIntegral Y]

def GenericZero (f : X ⟶ Y) (b : H X n 2) : Prop :=
  rootsPullback (pullback.fst f (geomPoint Y)) n 2 b = 0

theorem GenericZero.restrict {f : X ⟶ Y} {b : H X n 2} (hb : GenericZero f b)
    {i : S ⟶ X} {q : S ⟶ T} {j : T ⟶ Y} [IsIntegral T] [IsDominant j]
    (e : i ≫ f = q ≫ j) :
    GenericZero q (rootsPullback i n 2 b) := by
  obtain ⟨w,hw⟩ := lift_to_closure
    (fieldExtensionMap (AlgebraicClosure T.functionField) ≫ genericMap j)
  have he : geomPoint T ≫ j = w ≫ geomPoint Y := by
    unfold geomPoint
    rw [Category.assoc,← Category.assoc w,hw,Category.assoc]
    exact congrArg (_ ≫ ·) (pull_spec j).symm
  let v := pullback.fst q (geomPoint T)
  let a := pullback.snd q (geomPoint T)
  let l := pullback.lift (v ≫ i) (a ≫ w) (show (v ≫ i) ≫ f = (a ≫ w) ≫ geomPoint Y from by
    rw [Category.assoc,e,← Category.assoc,show v ≫ q = a ≫ geomPoint T from pullback.condition,
      Category.assoc,he,Category.assoc])
  unfold GenericZero at *
  rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,
    ← show l ≫ pullback.fst f (geomPoint Y) = v ≫ i from pullback.lift_fst ..,
    rootsPullback_comp,AddMonoidHom.comp_apply,hb,map_zero]

theorem GenericZero.generic {f : X ⟶ Y} {b : H X n 2} (hb : GenericZero f b) :
    geomRestriction (pullback.snd f (genericMorphism Y)) n
      (rootsPullback (pullback.fst f (genericMorphism Y)) n 2 b) = 0 := by
  let c := IsPullback.of_hasPullback f (genericMorphism Y)
  let v := pullback.fst f (genericMorphism Y)
  let a := pullback.snd f (genericMorphism Y)
  let d := (IsPullback.of_hasPullback a (fieldExtensionMap (AlgebraicClosure Y.functionField))).paste_horiz c
  have he : d.isoPullback.hom ≫ pullback.fst f (geomPoint Y) = geometricProjection a ≫ v :=
    d.isoPullback_hom_fst
  change rootsPullback (geometricProjection a) n 2 (rootsPullback v n 2 b) = 0
  unfold GenericZero at hb
  erw [← AddMonoidHom.comp_apply,← rootsPullback_comp,← he,rootsPullback_comp,
    AddMonoidHom.comp_apply,hb,map_zero]

end
end ConjectureE.SheafLift.LowDegree
