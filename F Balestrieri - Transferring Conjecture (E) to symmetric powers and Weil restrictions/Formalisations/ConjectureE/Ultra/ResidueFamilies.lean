import ConjectureE.Ultra.ResidueDiagonal

/-! # Integral diagonal families through every point -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
namespace ConjectureE.Ultra
open Infinitesimal SheafLift ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

open CurveMap ConjectureEGeometry.ChowFiniteOrder

variable {k : Type} [Field k] {X S T V : Scheme.{0}} (p : X ⟶ space k) [IsProper p] (n : ℕ)

theorem local_chart {O : Type} [CommRing O] [IsLocalRing O] (q : T ⟶ space k) [Smooth q]
    (w : space O ⟶ T) :
    ∃ (V : Scheme.{0}) (j : V ⟶ T) (z : space O ⟶ V), IsAffine V ∧ IsIntegral V ∧
      IsOpenImmersion j ∧ z ≫ j = w := by
  obtain ⟨B,i,hi,y,hy⟩ := Scheme.exists_Spec_apply_eq (w (IsLocalRing.closedPoint O))
  obtain ⟨U,hu,hI,hc⟩ := EtaleScheme.integral_neighbourhood (i ≫ q)
    ((Spec B).fromSpecResidueField y)
  let j := U.ι ≫ i
  have H : w (IsLocalRing.closedPoint O) ∈ Set.range j := by
    obtain ⟨v,hv⟩ := hu (show y ∈ Set.range ((Spec B).fromSpecResidueField y) from
      ⟨IsLocalRing.closedPoint ((Spec B).residueField y),(Spec B).fromSpecResidueField_apply _ _⟩)
    exact ⟨v,(congrArg i hv).trans hy⟩
  have hr : Set.range w ⊆ Set.range j := by
    rintro _ ⟨t,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint t).map w.continuous).mem_open
      j.isOpenEmbedding.isOpen_range H
  exact ⟨_,j,_,isAffine_of_isAffineHom U.ι,hI,inferInstance,IsOpenImmersion.lift_fac j w hr⟩

theorem enough_diagonal [CharZero k] [Smooth p] [IsIntegral X] (hn : 0 < n) :
    EnoughDiagonal p n := by
  intro x
  let a := X.fromSpecStalk x
  obtain ⟨T,v,hv,ha,w,hw⟩ := Plane.etale_local (F := X.presheaf.stalk x) p n hn a
  obtain ⟨V,j,z,hj,hi,ho,hz⟩ := local_chart (O := X.presheaf.stalk x) (v ≫ pairBase p) w
  have e : z ≫ j ≫ v = pullback.lift a a (show a ≫ p = a ≫ p from rfl) := by
    rw [← Category.assoc,hz,hw]
  have h₁ : z ≫ (j ≫ v) ≫ pullback.fst p p = a := by
    rw [← Category.assoc,e,pullback.lift_fst]
  have h₂ : z ≫ (j ≫ v) ≫ pullback.snd p p = a := by
    rw [← Category.assoc,e,pullback.lift_snd]
  let D : DiagonalFamily p n :=
    { T := V
      g := j ≫ v
      agree := by rw [Category.assoc,Category.assoc]; exact ha.pull j
      s := genericTo X x ≫ z
      fst := by rw [Category.assoc,h₁]; exact genericTo_stalk X x
      snd := by rw [Category.assoc,h₂]; exact genericTo_stalk X x }
  refine ⟨D,z (IsLocalRing.closedPoint (X.presheaf.stalk x)),?_⟩
  change ((j ≫ v) ≫ pullback.fst p p) (z _) = x
  rw [← Scheme.Hom.comp_apply,h₁]
  exact Scheme.fromSpecStalk_closedPoint

theorem simply_connected_residue [CharZero k] [Smooth p] [GeometricallyIntegral p]
    (hn : 0 < n) (hs : GeometricallySimplyConnected p) :
    ResidueAgreement p n := by
  haveI := GeometricallyIntegral.isIntegral_of_subsingleton p
  haveI := LocallyOfFiniteType.isLocallyNoetherian p
  exact residue_of_diagonal p n hn hs (enough_diagonal p n hn)
    (enough_diagonal (pairBase p) n hn)

end
end ConjectureE.Ultra
