import ConjectureE.CurveMap.ClopenCentre

/-! # The image of a marked point in the completion -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ConjectureEGeometry
open ConjectureEGeometry.PrincipalOrders
open scoped Polynomial nonZeroDivisors
namespace ConjectureE.CurveMap
open Family ZeroCycle PrincipalBaseChange Chow ChowPrincipalNorm ChowFiniteOrder
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open Implicit.Deformation
variable {k : Type} [Field k] {U Y : Scheme.{0}}

theorem stalk_open {C : Scheme.{0}} [IsIntegral Y] (j : C ⟶ Y)
    [IsOpenImmersion j] (w : Spec Y.functionField ⟶ C) (hw : w ≫ j = genericMorphism Y)
    (p : Y ⟶ Spec (.of k)) [IsSeparated p]
    (x : Spec (.of k) ⟶ C) (hx : x ≫ j ≫ p = 𝟙 _) (z : Y)
    (hz : (x ≫ j) (specPoint k).val = z) :
    ∃ d : Spec (Y.presheaf.stalk z) ⟶ C, genericTo Y z ≫ d = w ∧
      Spec.map (Y.residue z) ≫ d = Y.fromSpecResidueField z ≫ p ≫ x := by
  have he := (residue_section p (x ≫ j) (by rwa [Category.assoc]) z hz).symm
  have h : Spec.map (Y.residue z) ≫ Y.fromSpecStalk z =
      (Y.fromSpecResidueField z ≫ p ≫ x) ≫ j := by simpa only [Category.assoc] using he
  obtain ⟨d,hd⟩ : ∃ d, d ≫ j = Y.fromSpecStalk z :=
    ⟨_,IsOpenImmersion.lift_fac j _ (stalk_range j z _ _ h)⟩
  exact ⟨d,(cancel_mono j).mp (by rw [Category.assoc,hd,genericTo_stalk,hw]),
    (cancel_mono j).mp (by rw [Category.assoc,hd,h])⟩

theorem point_lift {C V : Scheme.{0}} (v : C ⟶ V) [IsOpenImmersion v]
    (x : Spec (.of k) ⟶ V) (z : Y) (p : Y ⟶ Spec (.of k))
    (d : Spec (Y.presheaf.stalk z) ⟶ C)
    (he : Spec.map (Y.residue z) ≫ d ≫ v = Y.fromSpecResidueField z ≫ p ≫ x) :
    ∃ b : Spec (.of k) ⟶ C, b ≫ v = x := by
  have h : Set.range x ⊆ Set.range v := by
    rintro _ ⟨s,rfl⟩
    let r := IsLocalRing.closedPoint (Y.residueField z)
    refine ⟨d (Spec.map (Y.residue z) r),?_⟩
    rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,he,Scheme.Hom.comp_apply,
      Scheme.Hom.comp_apply]
    exact congrArg x (Subsingleton.elim _ _)
  exact ⟨_,IsOpenImmersion.lift_fac v x h⟩

variable {S : Type} [CommRing S] {B C : Scheme.{0}} (u : U ⟶ Spec (.of S))
    [IsOpenImmersion u] (t : Spec (.of S) ⟶ B) [B.IsSeparated] (r : Spec (.of k) ⟶ B)
    (v : C ⟶ pullback (u ≫ t) r) [IsOpenImmersion v] [IsClosedImmersion v]
    [IsIntegral Y] (j : C ⟶ Y) [IsOpenImmersion j]
    (p : Y ⟶ Spec (.of k)) [IsSeparated p] (hp : j ≫ p = v ≫ pullback.snd _ _)
    (w : Spec Y.functionField ⟶ C) (hw : w ≫ j = genericMorphism Y)
    (x : Spec (.of k) ⟶ pullback (u ≫ t) r) (hx : x ≫ pullback.snd _ _ = 𝟙 _)

include hp hw hx in
theorem centre_image (z : Y) :
    Centre (Spec.preimage (w ≫ v ≫ pullback.fst _ _ ≫ u)).hom
      (atStalk p z) (Spec.preimage (x ≫ pullback.fst _ _ ≫ u)).hom ↔
      ∃ b : Spec (.of k) ⟶ C, b ≫ v = x ∧ (b ≫ j) (specPoint k).val = z := by
  rw [centre_spec]
  constructor
  · rintro ⟨g,hg,h⟩
    have hw' : w ≫ v ≫ pullback.snd _ _ = genericMorphism Y ≫ p := by
      rw [← hp,← Category.assoc,hw]
    obtain ⟨d,hd,hdp,he⟩ := lift_centre u t r v p z w hw' x hx g hg h
    obtain ⟨b,hb⟩ := point_lift v x z p d he
    haveI := genericTo_dominant Y z
    have hdj : d ≫ j = Y.fromSpecStalk z := by
      apply ext_of_isDominant_of_isSeparated p _ (genericTo Y z)
      · rw [← Category.assoc,hd,hw,genericTo_stalk]
      rw [Category.assoc,hp,hdp]
    have hb' : (Y.fromSpecResidueField z ≫ p) ≫ b = Spec.map (Y.residue z) ≫ d := by
      apply (cancel_mono v).mp
      rw [Category.assoc,hb,Category.assoc,Category.assoc,he]
    let s := IsLocalRing.closedPoint (Y.residueField z)
    refine ⟨b,hb,?_⟩
    rw [show (specPoint k).val = (Y.fromSpecResidueField z ≫ p) s from Subsingleton.elim _ _,
      ← Scheme.Hom.comp_apply,← Category.assoc,hb',Category.assoc,hdj]
    exact Scheme.fromSpecResidueField_apply _ _
  rintro ⟨b,hb,hz⟩
  have hbp : b ≫ j ≫ p = 𝟙 _ := by rw [hp,← Category.assoc,hb,hx]
  obtain ⟨d,hd,he⟩ := stalk_open j w hw p b hbp z hz
  refine ⟨d ≫ v ≫ pullback.fst _ _ ≫ u,?_,?_⟩
  · rw [← Category.assoc,hd]
  rw [← Category.assoc,he,Category.assoc,Category.assoc,← Category.assoc b,hb]

end
end ConjectureE.CurveMap
