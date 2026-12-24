import ConjectureE.ComparisonTheory.PointedChange
import ConjectureE.ComparisonTheory.ShrinkCover

/-! # Spreading a single affine étale covering chart -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Spread
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {Ω : Type} [Field Ω] {X Y S T V W : Scheme.{0}}
    {P Q L M : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ space Ω} {i : Y ⟶ X}
    {η : space Ω ⟶ S}

/-- Descent of an affine surjective étale morphism. The given source
is the exact geometric fibre, with its specified map to the target. -/
theorem affine_cover [IsAffine X] [IsAffine S] [IsLocallyNoetherian S]
    [LocallyOfFiniteType p] [IsAffine T]
    (h : IsPullback i q p η) (g : T ⟶ Y) [Etale g] [Surjective g] :
    ∃ (F : Stage η) (Z : Scheme.{0}) (_ : IsAffine Z) (j : T ⟶ Z)
      (r : Z ⟶ pullback p F.down),
      Etale r ∧ Surjective r ∧ IsPullback j g r (liftPoint h F) := by
  obtain ⟨F,V,hV,v,r,hr,sq⟩ := affine_model h g
  haveI := LocallyOfFiniteType.isLocallyNoetherian F.down
  obtain ⟨G,ho,he,hs⟩ := shrink_cover sq (liftPoint_cart h F)
  let a := pullback.fst (pullback.snd p F.down) G.down
  let e := (transition_cart (p := p) F G).isoPullback
  let w := pullback.fst r a
  let m := pullback.snd r a ≫ e.inv
  haveI : Etale m := inferInstanceAs (Etale (pullback.snd r a ≫ e.inv))
  haveI : Surjective m := inferInstanceAs (Surjective (pullback.snd r a ≫ e.inv))
  have cw : IsPullback w m r (transition p F G) := by
    refine (IsPullback.of_hasPullback r a).of_iso (Iso.refl _) (Iso.refl _)
      e.symm (Iso.refl _) (by simp [w]) (by simp [m]) (by simp) ?_
    exact (Category.comp_id _).trans (IsPullback.isoPullback_inv_fst _).symm
  have hv : v ≫ r = (g ≫ liftPoint h (F.comp G)) ≫ transition p F G := by
    rw [Category.assoc,liftPoint_transition,sq.w]
  let j := cw.lift v (g ≫ liftPoint h (F.comp G)) hv
  refine ⟨F.comp G,_,inferInstance,j,m,inferInstance,inferInstance,?_⟩
  apply IsPullback.of_right _ (cw.lift_snd ..) cw
  rw [cw.lift_fst,liftPoint_transition]
  exact sq

end
end ConjectureE.SheafLift.Spread
