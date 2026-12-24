import ConjectureE.BrauerGeometry.MinorsDense
import ConjectureE.BrauerGeometry.MinorsCharts

/-! # Flatness of the marked closure after blowing up the ideal of minors -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.BrauerGeometry.Minors
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 930000
set_option maxRecDepth 3500

variable {R A S B : CommRingCat.{0}} {X Y Z : Scheme.{0}} {m : ℕ}

theorem flat_restrict (p : Y ⟶ X) [IsFinite p] (U : X.Opens)
    (hU : IsAffineOpen U) (hb : Based (p.app U) m) : Flat (p ∣_ U) := by
  letI := (p.app U).hom.toAlgebra
  obtain ⟨e⟩ := hb
  haveI : Module.Free Γ(X,U) Γ(Y,p ⁻¹ᵁ U) := Module.Free.of_basis e
  haveI : Flat (Spec.map (p.app U)) := Flat.SpecMap_iff.mpr
    (show Module.Flat Γ(X,U) Γ(Y,p ⁻¹ᵁ U) from inferInstance)
  have he : p ∣_ U = (hU.preimage p).isoSpec.hom ≫ Spec.map (p.app U) ≫ hU.isoSpec.inv := by
    apply (cancel_mono U.ι).mp
    rw [(isPullback_morphismRestrict p U).w, Category.assoc, Category.assoc,
      hU.isoSpec_inv_ι,(SpreadCover.open_chart p U hU).w,
      ← (hU.preimage p).isoSpec_inv_ι, Category.assoc _ (p ⁻¹ᵁ U).ι,Iso.hom_inv_id_assoc]
  rw [he]
  infer_instance

/-- A finite family agreeing on a schematically dense open with the original
flat family, and closed in its base change, is flat as soon as the base
modification factors through the blow-up of the ideal of evaluation minors. -/
theorem flat {V C D W : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsIntegral V] [IsLocallyNoetherian V] [Nonempty W]
    (p : Y ⟶ X) [IsFinite p] (a : D ⟶ Y) (b : D ⟶ W) (o : W ⟶ X) [IsOpenImmersion o]
    [Flat b] (sq : IsPullback a b p o) (rk : ∀ x, b.finrank x = m)
    (q : C ⟶ V) [IsFinite q] (d : D ⟶ C) [IsSchemeTheoreticallyDominant d]
    (w : W ⟶ V) [IsOpenImmersion w] (sq' : IsPullback d b q w)
    (r : V ⟶ (sheaf p m).blowUp) (hr : w ≫ r ≫ (sheaf p m).blowUpπ = o)
    (g : C ⟶ Y) (hg : g ≫ p = q ≫ r ≫ (sheaf p m).blowUpπ)
    [IsClosedImmersion (pullback.lift g q hg)] (ha : d ≫ g = a) : Flat q := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @Flat)
  intro x
  obtain ⟨T,U,hx,hT,hU,ht,gen⟩ := charts p r x
  exact ⟨T,hx,flat_restrict q T hT (based_on sq rk sq' hr hg ha hU hT ht ⟨x,hx⟩ gen)⟩

end
end ConjectureE.BrauerGeometry.Minors
