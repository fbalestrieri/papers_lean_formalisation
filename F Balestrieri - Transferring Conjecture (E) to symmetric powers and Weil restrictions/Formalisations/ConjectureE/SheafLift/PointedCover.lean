import ConjectureE.SheafLift.AffineEtaleSection
import ConjectureE.CurveMap.GeometricTriviality
import Mathlib.RingTheory.Henselian

/-! # Pointed finite étale covers of a fibration -/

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
variable {k : Type} [Field k] [CharZero k]

theorem pointed_integral [IsIntegral X] (p : X ⟶ space k) [Smooth p]
    (x : space k ⟶ X) (hx : x ≫ p = 𝟙 _) : GeometricallyIntegral p := by
  obtain ⟨B,hB,i,hi,ht⟩ := integral_chart p (x (IsLocalRing.closedPoint k))
  haveI := (affine_isIntegral_iff B).mpr hB
  haveI := open_dominant_map i
  haveI : QuasiCompact i := by
    haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
    infer_instance
  have hr : Set.range x ⊆ Set.range i := by
    rintro _ ⟨y,rfl⟩
    rwa [Subsingleton.elim y (IsLocalRing.closedPoint k)]
  let l := IsOpenImmersion.lift i x hr
  have hl : l ≫ i = x := IsOpenImmersion.lift_fac ..
  haveI := geometric_integral_id (space k)
  have he := geometric_comp_section (𝟙 (space k)) (i ≫ p) (genericMorphism _ ≫ l)
    (by rw [Category.assoc,← Category.assoc l,hl,hx,Category.comp_id])
  rw [Category.comp_id] at he
  exact geometric_descends p i

variable [IsIntegral Y] (p : Y ⟶ space k) [Smooth p] (f : X ⟶ Y)
    [Smooth f] [IsProper f] [GeometricallyIntegral f]
    (hf : GeometricallySimplyConnected (pullback.snd f (genericMorphism Y)))

include hf p in
theorem pointed_cover [IsIntegral T] (g : T ⟶ X) [IsFinite g] [Etale g]
    (s : Y ⟶ T) (hs : s ≫ g ≫ f = 𝟙 _) : IsIso g := by
  let c := IsPullback.of_hasPullback f (genericMorphism Y)
  let u := pullback.fst f (genericMorphism Y)
  let a := pullback.snd f (genericMorphism Y)
  let v := pullback.fst g u
  let b := pullback.snd g u
  let sq := (IsPullback.of_hasPullback g u).paste_vert c
  haveI := generic_integral sq
  let y := sq.lift (genericMorphism Y ≫ s) (𝟙 _)
    (by rw [Category.assoc,hs,Category.comp_id,Category.id_comp])
  haveI : CharZero Y.functionField :=
    charZero_of_injective_ringHom (Spec.preimage (genericMorphism Y ≫ p)).hom.injective
  haveI : GeometricallyIntegral (b ≫ a) := pointed_integral (b ≫ a) y (sq.lift_snd ..)
  haveI := geometric_cover_iso a hf b
  haveI : IsIntegral (pullback f (genericMorphism Y)) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ c
  haveI := generic_dominant Y
  haveI : IsIntegral X := integral_of_flat_pullback c.flip
  haveI := open_dominant_map g
  haveI := open_dominant_map f
  let l := c.lift (genericMorphism X) (genericMap f) (pull_spec f).symm
  apply iso_of_generic_section g (normal_smooth (f ≫ p)) (l ≫ inv b ≫ v)
  rw [Category.assoc,Category.assoc,show v ≫ g = b ≫ u from pullback.condition,
    IsIso.inv_hom_id_assoc]
  exact c.lift_fst ..

end
end ConjectureE.SheafLift.LowDegree
