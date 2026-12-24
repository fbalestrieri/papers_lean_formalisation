import ConjectureE.ComparisonTheory.OpenLineProduct
import ConjectureE.GeometricCohomology.Jets.FibrePoints

/-! # A chosen scheme fibre and its analytic model -/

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

abbrev projection (p : B ⟶ Spec CField) (f : X ⟶ B) := analyticMap f (show f ≫ p = f ≫ p from rfl)

def fibreModel (x : Pt p) (H : IsPullback f₁ f₂ f (morphism x)) :
    Pt f₂ ≃ₜ fibre (projection p f) x :=
  (iso_homeo H.isoPullback.hom H.isoPullback_hom_snd).trans (Fibres.homeo f x)

theorem fibreModel_eq (x : Pt p) (H : IsPullback f₁ f₂ f (morphism x)) (z : Pt f₂) :
    morphism (fibreModel x H z).val = morphism z ≫ f₁ := by
  change (morphism z ≫ H.isoPullback.hom) ≫ pullback.fst f (morphism x) = _
  rw [Category.assoc,H.isoPullback_hom_fst]

theorem smooth (L : OpenLine p f) : Smooth f := by
  haveI : Smooth L.a := MorphismProperty.of_isPullback (P := @Smooth) L.cart.flip
    Curve.line_smooth
  exact L.eq ▸ (inferInstance : Smooth (L.w ≫ L.j ≫ L.a))

theorem fibre_connected (L : OpenLine p f) (x : Pt p) [AlgebraicGeometry.IsIntegral F]
    (H : IsPullback f₁ f₂ f (morphism x)) : PathConnectedSpace (fibre (projection p f) x) := by
  haveI : Smooth f₂ := MorphismProperty.of_isPullback (P := @Smooth) H (smooth L)
  haveI := Connected.path_connected f₂
  exact (fibreModel x H).surjective.pathConnectedSpace (fibreModel x H).continuous

theorem contractible_base (p : B ⟶ Spec CField) [Smooth p] :
    StronglyLocallyContractibleSpace (points p) := by
  constructor
  intro x
  obtain ⟨m,C,hx⟩ := Comparison.point_chart p x
  exact chart_contractible C hx

end LineBundle
end Jet.Analytification

end
end ConjectureE.GeometricCohomology
