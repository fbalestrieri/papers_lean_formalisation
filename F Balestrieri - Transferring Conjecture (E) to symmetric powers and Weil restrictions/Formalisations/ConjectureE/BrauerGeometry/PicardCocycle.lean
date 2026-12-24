import ConjectureE.GeometricCohomology.Restriction.SchemeArcs

/-! # Holomorphic additive cocycles on complex varieties -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ComplexPoints
namespace ConjectureE.BrauerGeometry.Picard
open GeometricCohomology GeometricCohomology.Jet.Analytification Lefschetz.Cartan Lefschetz.Analytic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 930000
set_option maxRecDepth 3500

/-- Local holomorphic primitives for every additive cocycle on a finite
analytic open cover. Holomorphy is tested by the complex analytic arcs of X. -/
def CocycleZero {X : Scheme.{0}} (p : X ⟶ Spec CField) : Prop :=
  ∀ (ι : Type) [Fintype ι] (U : ι → Set (Pt p)),
    (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
    ∀ g : ι → ι → Pt p → ℂ,
      (∀ i j, Hol (arcs p) (g i j) (U i ∩ U j)) →
      (∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → g i j x + g j k x = g i k x) →
      ∃ f : ι → Pt p → ℂ, (∀ i, Hol (arcs p) (f i) (U i)) ∧
        ∀ i j x, x ∈ U i → x ∈ U j → g i j x = f i x - f j x

end
end ConjectureE.BrauerGeometry.Picard
