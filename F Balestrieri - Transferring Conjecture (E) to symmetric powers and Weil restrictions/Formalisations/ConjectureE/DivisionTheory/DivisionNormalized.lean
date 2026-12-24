import ConjectureE.DivisionTheory.DivisionAllPowers
import ConjectureE.GeometricCohomology.TrivialNear

/-! # A normalized line class is detected on the generic fibre -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.DivisionTheory.Division
open Hypersurface Infinitesimal ProjectiveSpace SheafLift
open ConjectureEGeometry.AuxiliaryProduct ConjectureEGeometry.AffineCover
open PrincipalOrders ChowFiniteOrder Pic.Frame Divisor
open scoped Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500

variable {X Y S T V W L B D Z U : Scheme.{0}} {R A : Type} [CommRing R] [CommRing A]
    {k E F : Type} [Field k] [Field E] [Field F] {m n r : ℕ}
local notation "pt" K:arg => Spec (CommRingCat.of K)

open Pic
variable [IsIntegral X] [IsIntegral Y]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]
    {f : X ⟶ Y} [Flat f] [IsDominant f] [IntegralOverDivisors f]
    {s : Y ⟶ X} {v : S ⟶ X} {a : S ⟶ Spec Y.functionField}
    (sq : IsPullback v a f (genericMorphism Y))

include sq in
theorem normalized_zero (hs : s ≫ f = 𝟙 Y) (c : H X)
    (hz : cohomologicalPullback s 1 c = 0)
    (he : cohomologicalPullback v 1 c = 0) : c = 0 := by
  obtain ⟨z,rfl⟩ := onto c
  choose P hp using near z
  let j := sq.lift (genericMorphism Y ≫ s) (𝟙 _)
    (by rw [Category.assoc,hs,Category.comp_id,Category.id_comp])
  have hj : j ≫ v = genericMorphism Y ≫ s := sq.lift_fst ..
  have ej : j ≫ a = 𝟙 _ := sq.lift_snd ..
  haveI : Mono v := MorphismProperty.of_isPullback (P := fun _ _ i => Mono i) sq.flip
    (inferInstanceAs (Mono (genericMorphism Y)))
  haveI : Flat v := MorphismProperty.of_isPullback (P := @Flat) sq.flip
    (GenericMultiplicity.flat_fromSpecStalk _ _)
  let t := j (IsLocalRing.closedPoint Y.functionField)
  haveI : Nonempty S := ⟨t⟩
  obtain ⟨g,hg⟩ := flat_lift v
  rw [pull_cls,cls_zero] at he
  obtain ⟨b,hb⟩ := he
  let F := full hb
  have hf : At j F := at_point (A := F) (full_mem hb _)
  have hF : At g F := generic_flat hg (A := F) (full_mem hb t)
  rw [pull_cls,cls_zero] at hz
  obtain ⟨d,hd⟩ := hz
  let L := full hd
  have hL : ∀ y, y ∈ L.domain := full_mem hd
  have hl := through_of_mem (hL (genericPoint Y))
  obtain ⟨u,hu⟩ := Pic.Frame.normalize hj hf hl a ej _
    (marked_of_mem s (hp (s (genericPoint Y))))
  let D := equations hg hF u hp
  have hd (x : X) : D x ∈ Regular (X := X) x := by
    refine regular_of_powers _ (fun n hn => ?_)
    apply Divisor.everywhere (datum hg hF u hp) s f hs hn
    · intro w hw
      obtain ⟨t,rfl,_⟩ := Scheme.exists_preimage_of_isPullback sq w
        (IsLocalRing.closedPoint Y.functionField) (hw.trans Scheme.fromSpecStalk_closedPoint.symm)
      have hr := ratio_regular hg (through_change (v := v) hg (through_of_mem (hp (v t))))
        hF (t := t) (by rw [domain_change];exact hp (v t)) (full_mem hb _)
      haveI := stalk_iso v
      exact power_of_regular ((Regular _).div_mem hr ((on_open g v hg u).regular t)) _
    intro y
    exact coord_along hg hF u hj hf hl (hL y) _ (hp (s y)) (hu _ (marked_of_mem s (hp (s y)))) _
  have ep (x t : X) : D x / D t = Pic.Frame.ratio (through_of_mem (hp x)) (through_of_mem (hp t)) :=
    coord_div hg hF u _ _
  rw [cls_zero]
  apply trivial_of_equations (j := 𝟙 X) (Category.comp_id (genericMorphism X)) P hp D
  · exact fun x y => (ep x y).symm
  intro x t _ ht
  have h := regular_ratio (through_of_mem (hp x)) (through_of_mem (hp t)) ht (hp t)
  rw [← ep] at h
  exact (div_mul_cancel (D x) (D t)) ▸ (Regular (X := X) t).mul_mem h (hd t)

end
end ConjectureE.DivisionTheory.Division
