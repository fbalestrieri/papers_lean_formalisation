import ConjectureE.ComparisonTheory.OpenLineComplement

/-! # Analytic local triviality of a relative affine curve -/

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

variable (L : OpenLine p f)

theorem covered [Smooth p] {q : X ⟶ Spec CField}
    (hv : L.w ≫ L.j ≫ L.a ≫ p = q) (he : f ≫ p = q) :
    LocalProduct (analyticMap f he) := by
  subst q
  haveI : Smooth L.a := MorphismProperty.of_isPullback (P := @Smooth) L.cart.flip
    Curve.line_smooth
  have H := (punctured L).cover (g := analyticMap L.w (p := L.j ≫ L.a ≫ p) rfl)
    (Covering.finite_etale _ _) (Comparison.contractible_local p)
  have he' : analyticMap f he = analyticMap L.w (p := L.j ≫ L.a ≫ p) rfl ≫ projU L := by
    apply TopCat.ext
    intro x
    apply Subtype.ext
    change morphism x ≫ f = (morphism x ≫ L.w) ≫ L.j ≫ L.a
    rw [Category.assoc,L.eq]
  exact he'.symm ▸ H

include L in
/-- Finite étale covers of the complement of a finite étale divisor
in the affine line over a smooth complex scheme are analytic fibre bundles. -/
theorem local_product [Smooth p] :
    LocalProduct (analyticMap f (show f ≫ p = f ≫ p from rfl)) := by
  apply covered L _ rfl
  rw [← Category.assoc L.j L.a p,← Category.assoc,L.eq]

end LineBundle
end Jet.Analytification

end
end ConjectureE.GeometricCohomology
