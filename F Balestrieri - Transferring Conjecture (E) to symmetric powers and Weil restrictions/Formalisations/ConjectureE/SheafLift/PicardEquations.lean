import ConjectureE.SheafLift.FrameCoordinates

/-! # Local n-th roots for the rational equations of a line bundle -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Pic
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {U V W : X.Etale}
attribute [local instance] inverse_additive inverse_left

open UnitChart Divisor ChowFiniteOrder

namespace Frame
variable {z : Rep X} {R : CommRingCat.{0}} {A B C : Frame z}

variable [IsIntegral X] [IsIntegral Y]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]
    {n : ℕ} {f : X ⟶ Y} [Flat f] [IsDominant f] [IntegralOverDivisors f]
    {s : Y ⟶ X} {v : S ⟶ X} {a : S ⟶ Spec Y.functionField}
    (sq : IsPullback v a f (genericMorphism Y))

include sq in
theorem divisible_equations (hs : s ≫ f = 𝟙 Y) (hn : 0 < n)
    (hz : cohomologicalPullback s 1 (cls z) = 0)
    (he : ∃ t, cohomologicalPullback v 1 (cls z) = n • t)
    {P : X → Frame z} (hp : ∀ t, t ∈ (P t).domain) :
    ∃ D : X → X.functionFieldˣ, (∀ t, Power n t (D t)) ∧
      ∀ x t, D x / D t = ratio (through_of_mem (hp x)) (through_of_mem (hp t)) := by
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
  obtain ⟨e,he⟩ := he
  obtain ⟨w,rfl⟩ := onto e
  rw [pull_cls,multiple_iff] at he
  obtain ⟨b,hb⟩ := he
  obtain ⟨B,hB⟩ := near w t
  let F := raised hb B
  have hf : At j F := at_point (A := F) hB
  have hF : At g F := generic_flat hg (A := F) hB
  rw [pull_cls,cls_zero] at hz
  obtain ⟨d,hd⟩ := hz
  let L := full hd
  have hL : ∀ y, y ∈ L.domain := full_mem hd
  have hl := through_of_mem (hL (genericPoint Y))
  obtain ⟨u,hu⟩ := normalize hj hf hl a ej _
    (marked_of_mem s (hp (s (genericPoint Y))))
  refine ⟨equations hg hF u hp,?_,fun x t => coord_div hg hF u _ _⟩
  apply Divisor.everywhere (datum hg hF u hp) s f hs hn
  · intro x hx
    obtain ⟨t,rfl,_⟩ := Scheme.exists_preimage_of_isPullback sq x
      (IsLocalRing.closedPoint Y.functionField) (hx.trans Scheme.fromSpecStalk_closedPoint.symm)
    exact coord_generic hg u hb (generic_flat hg hB) _ (hp (v t))
  intro y
  exact coord_along hg hF u hj hf hl (hL y) _ (hp (s y)) (hu _ (marked_of_mem s (hp (s y)))) _

end Frame

end
end ConjectureE.SheafLift.Pic
