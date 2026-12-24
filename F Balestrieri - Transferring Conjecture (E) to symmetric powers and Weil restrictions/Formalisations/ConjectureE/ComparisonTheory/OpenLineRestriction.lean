import ConjectureE.ComparisonTheory.OpenLineModel

/-! # Comparison of restriction to the chosen fibre -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

namespace Jet.Analytification

open Topology Filter CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ComplexPoints AuxiliaryTopology Hypersurface
open ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
open ConjectureE.SheafLift

namespace LineBundle

open ConjectureE.ComparisonTheory Lefschetz.Analytic Node.BundleLeray
variable {X Y S T B : Scheme.{0}} {p : B ⟶ Spec CField} {f : X ⟶ B}

open Node.Direct Node.Cohomology
variable {C D F : Scheme.{0}} {h : C ⟶ B} {q : Y ⟶ C} {g : Y ⟶ X}
    {s : C ⟶ Y} {c : Spec CField ⟶ C} {f₁ : F ⟶ X} {f₂ : F ⟶ Spec CField}
    {q₁ : D ⟶ Y} {q₂ : D ⟶ Spec CField}

theorem assoc_over (p : B ⟶ Spec CField) (w : g ≫ f = q ≫ h) :
    g ≫ f ≫ p = q ≫ h ≫ p := by rw [← Category.assoc,w,Category.assoc]

theorem analytic_comm (p : B ⟶ Spec CField) (w : g ≫ f = q ≫ h) :
    analyticMap g (assoc_over p w) ≫ projection p f =
      projection (h ≫ p) q ≫ projection p h := by
  apply TopCat.ext
  intro z
  apply Subtype.ext
  change (morphism z ≫ g) ≫ f = (morphism z ≫ q) ≫ h
  rw [Category.assoc,w,Category.assoc]

theorem sec_comp (p : C ⟶ Spec CField) (hs : s ≫ q = 𝟙 C) :
    s ≫ q ≫ p = p := by rw [← Category.assoc,hs,Category.id_comp]

theorem analytic_section (p : C ⟶ Spec CField) (hs : s ≫ q = 𝟙 C) :
    analyticMap s (sec_comp p hs) ≫ projection p q = 𝟙 _ := by
  apply TopCat.ext
  intro z
  apply Subtype.ext
  change (morphism z ≫ s) ≫ q = morphism z
  rw [Category.assoc,hs,Category.comp_id]

theorem model_zero (p : B ⟶ Spec CField) (w : g ≫ f = q ≫ h) (y : Pt (h ≫ p))
    (H : IsPullback f₁ f₂ f (morphism (projection p h y)))
    (J : IsPullback q₁ q₂ q (morphism y))
    (d : D ⟶ F) (hd : d ≫ f₁ = q₁ ≫ g) (hd' : d ≫ f₂ = q₂)
    {K : Type} [CommRing K] (h₁ : ∀ a, restrict (analyticMap d hd') K 1 a = 0) :
    ∀ a, restrict (onFibre (analytic_comm p w) y) K 1 a = 0 := by
  let i : points f₂ ≅ fibre (projection p f) (projection p h y) :=
    TopCat.isoOfHomeo (fibreModel (projection p h y) H)
  let j : points q₂ ≅ fibre (projection (h ≫ p) q) y := TopCat.isoOfHomeo (fibreModel y J)
  have he : j.hom ≫ onFibre (analytic_comm p w) y = analyticMap d hd' ≫ i.hom := by
    apply TopCat.ext
    intro z
    apply Subtype.ext
    apply Subtype.ext
    change morphism (fibreModel y J z).val ≫ g =
      morphism (fibreModel (projection p h y) H (overMap d hd' z)).val
    rw [fibreModel_eq,fibreModel_eq]
    change (morphism z ≫ q₁) ≫ g = (morphism z ≫ d) ≫ f₁
    rw [Category.assoc,Category.assoc,hd]
  intro a
  have H' : Function.LeftInverse (restrict j.inv K 1) (restrict j.hom K 1) := by
    intro t
    rw [← restrict_comp,j.inv_hom_id,restrict_id]
  apply H'.injective
  rw [← restrict_comp,he,restrict_comp,h₁,map_zero]

end LineBundle
end Jet.Analytification

end
end ConjectureE.GeometricCohomology
