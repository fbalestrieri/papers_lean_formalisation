import ConjectureE.ComparisonTheory.CurveDescent
import ConjectureE.ComparisonTheory.OpenLineRestriction
import ConjectureE.ComparisonTheory.OpenLineFibreTwo
import ConjectureE.ComparisonTheory.CurveConnected

/-! # Leray descent for morphisms of algebraic families of affine curves -/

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

/-- Descent of degree one and two from a morphism killing the first
cohomology on a single algebraic fibre of an open line family. -/
theorem descends [Smooth p] [Etale h] [AlgebraicGeometry.IsIntegral C]
    [AlgebraicGeometry.IsIntegral D] (L : OpenLine p f) (M : OpenLine (h ≫ p) q)
    (w : g ≫ f = q ≫ h) (hs : s ≫ q = 𝟙 C) (hc : c ≫ h ≫ p = 𝟙 _)
    (H : IsPullback f₁ f₂ f (c ≫ h)) (J : IsPullback q₁ q₂ q c)
    (d : D ⟶ F) (hd : d ≫ f₁ = q₁ ≫ g) (hd' : d ≫ f₂ = q₂)
    {K : Type} [CommRing K] (h₁ : ∀ a, restrict (analyticMap d hd') K 1 a = 0)
    {k : ℕ} (hk : 0 < k) (hk' : k ≤ 2) (u : Singular (points (f ≫ p)) K k) :
    ∃ t : Singular (points (h ≫ p)) K k,
      restrict (analyticMap g (assoc_over p w)) K k u =
      restrict (analyticMap q (p := h ≫ p) rfl) K k t := by
  let y : Pt (h ≫ p) := ⟨c,hc.trans sp_id.symm⟩
  haveI := contractible_base p
  haveI := contractible_base (h ≫ p)
  haveI : PathConnectedSpace (points (h ≫ p)) := Connected.path_connected (h ≫ p)
  have hf := (local_product M).path_connected y (fibre_connected M y J)
  exact Node.BundleLeray.descends (analytic_comm p w) (analytic_section (h ≫ p) hs)
    (local_product L) (local_product M) hf y (model_zero p w y H J d hd hd' h₁)
    hk hk' (fun _ x => fibre_two L x K) u

end LineBundle
end Jet.Analytification

end
end ConjectureE.GeometricCohomology
