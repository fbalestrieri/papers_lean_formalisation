import ConjectureE.SheafLift.GeometricGenericClass

/-! # Exactness for smooth fibrations with simply connected geometric fibres -/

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
variable {k : Type} [Field k] [CharZero k] [IsIntegral Y]
    (p : Y ⟶ space k) [Smooth p] (f : X ⟶ Y)
    [Smooth f] [IsProper f] [GeometricallyIntegral f]

include p in
theorem appears_on_base (hf : SimpleFibres f) (hn : 0 < n)
    (s : Y ⟶ X) (hs : s ≫ f = 𝟙 _) (b : H X n 2) (hb : GenericZero f b) :
    b ∈ (rootsPullback f n 2).range := by
  let c := IsPullback.of_hasPullback f (genericMorphism Y)
  let v := pullback.fst f (genericMorphism Y)
  let a := pullback.snd f (genericMorphism Y)
  haveI : CharZero Y.functionField :=
    charZero_of_injective_ringHom (Spec.preimage (genericMorphism Y ≫ p)).hom.injective
  haveI : IsIntegral (pullback f (genericMorphism Y)) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ c
  haveI := generic_dominant Y
  haveI : IsIntegral X := integral_of_flat_pullback c.flip
  obtain ⟨z,hz⟩ := geometric_kernel hn (simply_connected_first a (hf.change c).over hn)
    (AddMonoidHom.mem_ker.mpr hb.generic)
  let t := c.lift (genericMorphism Y ≫ s) (𝟙 _)
    (by rw [Category.assoc,hs,Category.comp_id,Category.id_comp])
  have ht : t ≫ v = genericMorphism Y ≫ s := c.lift_fst ..
  have ha : t ≫ a = 𝟙 _ := c.lift_snd ..
  have H := congrArg (rootsPullback t n 2) hz
  change rootsPullback t n 2 (rootsPullback a n 2 z) = rootsPullback t n 2 (rootsPullback v n 2 b) at H
  rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,ha,rootsPullback_id,AddMonoidHom.id_apply,
    ← AddMonoidHom.comp_apply,← rootsPullback_comp,ht,rootsPullback_comp,AddMonoidHom.comp_apply] at H
  refine ⟨rootsPullback s n 2 b,sub_eq_zero.mp (Pic.detect p c hs hn _ ?_ ?_)⟩
  · have e : v ≫ f = a ≫ genericMorphism Y := c.w
    change rootsPullback v n 2 _ = _
    rw [map_sub,← AddMonoidHom.comp_apply,← rootsPullback_comp,e,rootsPullback_comp,
      AddMonoidHom.comp_apply,← H]
    exact sub_eq_zero.mpr hz
  · rw [map_sub,← AddMonoidHom.comp_apply,← rootsPullback_comp,hs,rootsPullback_id,
      AddMonoidHom.id_apply,sub_self]

include p in
theorem descend (hf : SimpleFibres f) (hn : 0 < n) (b : H X n 2) (hb : GenericZero f b) :
    b ∈ (rootsPullback f n 2).range := by
  haveI := direct_iso p f n
  obtain ⟨a,rfl⟩ := represented b
  apply low_degree f (vanishing_first p f hf hn)
  apply trivial_of_test
  intro t
  obtain ⟨V,j,⟨w,hw⟩,hi,_,s,hs⟩ := test_section p f (Brauer.topTest Y) t
  have he : j.left = V.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w j)
  haveI := V.prop
  haveI : IsDominant V.hom := open_dominant_map (X := V.left) (Y := Y) V.hom
  exact ⟨V,⟨w,by rw [← he]; exact hw⟩,
    appears_on_base (Y := V.left) (X := (changed f V).left) (V.hom ≫ p)
      (projTest f V) (change_fibres f hf V) hn s hs _ (hb.restrict (projTest_w f V).symm)⟩

end
end ConjectureE.SheafLift.LowDegree
