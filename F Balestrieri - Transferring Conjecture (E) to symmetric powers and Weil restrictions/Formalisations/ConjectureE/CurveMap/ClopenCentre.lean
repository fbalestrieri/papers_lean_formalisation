import ConjectureE.CurveMap.StalkCentre

/-! # Centres in an open and closed component of a plane chart -/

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

theorem stalk_range {A : Scheme.{0}} (u : U ⟶ A) [IsOpenImmersion u]
    (z : Y) (g : Spec (Y.presheaf.stalk z) ⟶ A)
    (b : Spec (Y.residueField z) ⟶ U) (h : Spec.map (Y.residue z) ≫ g = b ≫ u) :
    Set.range g ⊆ Set.range u := by
  let r := IsLocalRing.closedPoint (Y.residueField z)
  have he : g (IsLocalRing.closedPoint (Y.presheaf.stalk z)) ∈ u.opensRange := by
    refine Scheme.Hom.mem_opensRange.mpr ⟨b r,?_⟩
    rw [← Scheme.Hom.comp_apply,← h,Scheme.Hom.comp_apply,Scheme.SpecMap_residue_apply]
  rintro _ ⟨x,rfl⟩
  apply Scheme.Hom.mem_opensRange.mp
  change x ∈ g ⁻¹ᵁ u.opensRange
  rw [Scheme.preimage_eq_top_of_closedPoint_mem g he]
  trivial

theorem clopen_lift {C V T Z : Scheme.{0}} (v : C ⟶ V) [IsOpenImmersion v]
    [IsClosedImmersion v] (b : T ⟶ V) (l : Z ⟶ T) [IsDominant l]
    (w : Z ⟶ C) (hw : l ≫ b = w ≫ v) : ∃ d : T ⟶ C, d ≫ v = b := by
  have h : Set.range b ⊆ Set.range v := by
    rintro _ ⟨x,rfl⟩
    change x ∈ b ⁻¹' Set.range v
    refine ((v.isClosedMap.isClosed_range.preimage b.continuous).closure_subset)
      (closure_mono ?_ (l.denseRange x))
    rintro _ ⟨y,rfl⟩
    exact ⟨w y,congrArg (fun m : Z ⟶ V => m y) hw.symm⟩
  exact ⟨_,IsOpenImmersion.lift_fac v b h⟩

variable {A B C : Scheme.{0}} (u : U ⟶ A) [IsOpenImmersion u]
    (t : A ⟶ B) [B.IsSeparated] (r : Spec (.of k) ⟶ B)
    (v : C ⟶ pullback (u ≫ t) r) [IsOpenImmersion v] [IsClosedImmersion v]
    [IsIntegral Y] (p : Y ⟶ Spec (.of k)) (z : Y)
    (w : Spec Y.functionField ⟶ C) (hw : w ≫ v ≫ pullback.snd _ _ = genericMorphism Y ≫ p)
    (x : Spec (.of k) ⟶ pullback (u ≫ t) r) (hx : x ≫ pullback.snd _ _ = 𝟙 _)

include hw hx in
theorem lift_centre (g : Spec (Y.presheaf.stalk z) ⟶ A)
    (hg : genericTo Y z ≫ g = w ≫ v ≫ pullback.fst _ _ ≫ u)
    (h : Spec.map (Y.residue z) ≫ g = Y.fromSpecResidueField z ≫ p ≫ x ≫ pullback.fst _ _ ≫ u) :
    ∃ d : Spec (Y.presheaf.stalk z) ⟶ C, genericTo Y z ≫ d = w ∧
      d ≫ v ≫ pullback.snd _ _ = Y.fromSpecStalk z ≫ p ∧
      Spec.map (Y.residue z) ≫ d ≫ v = Y.fromSpecResidueField z ≫ p ≫ x := by
  haveI := genericTo_dominant Y z
  let b := Y.fromSpecResidueField z ≫ p ≫ x ≫ pullback.fst _ _
  have hb : Spec.map (Y.residue z) ≫ g = b ≫ u := by simp only [b,Category.assoc,h]
  obtain ⟨l,hl⟩ : ∃ l, l ≫ u = g := ⟨_,IsOpenImmersion.lift_fac u g (stalk_range u z g b hb)⟩
  have hl' : genericTo Y z ≫ l = w ≫ v ≫ pullback.fst _ _ := by
    apply (cancel_mono u).mp
    simp only [Category.assoc,hl,hg]
  have hc : l ≫ u ≫ t = (Y.fromSpecStalk z ≫ p) ≫ r := by
    apply ext_of_isDominant (genericTo Y z)
    rw [← Category.assoc,hl',Category.assoc,Category.assoc,pullback.condition,
      ← Category.assoc,← Category.assoc,Category.assoc w,hw]
    simp only [Category.assoc,← Category.assoc (genericTo Y z) (Y.fromSpecStalk z),
      genericTo_stalk]
  let a := pullback.lift l (Y.fromSpecStalk z ≫ p) hc
  have ha : genericTo Y z ≫ a = w ≫ v := by
    apply pullback.hom_ext
    · simp only [a,Category.assoc,pullback.lift_fst,hl']
    rw [Category.assoc,Category.assoc,hw]
    simp only [a,pullback.lift_snd,← Category.assoc,genericTo_stalk]
  obtain ⟨d,hd⟩ := clopen_lift v a _ _ ha
  refine ⟨d,(cancel_mono v).mp (by rw [Category.assoc,hd,ha]),?_,?_⟩
  · rw [← Category.assoc,hd]
    exact pullback.lift_snd _ _ _
  rw [hd]
  apply pullback.hom_ext
  · apply (cancel_mono u).mp
    simp only [a,Category.assoc,pullback.lift_fst_assoc,hl,h]
  simp only [a,Category.assoc,pullback.lift_snd,hx,Category.comp_id,
    Scheme.fromSpecResidueField]

end
end ConjectureE.CurveMap
