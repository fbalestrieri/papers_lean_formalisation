import ConjectureE.GeometricCohomology.Jets.SmoothCut

/-! # Nonempty smooth open strata of bounded dimension -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Jet.Stratification

open Topology CategoryTheory AlgebraicGeometry TopologicalSpace

variable {X Y : Scheme.{0}} {k : Type} [Field k] [PerfectField k] [Infinite k] {n : ℕ}

theorem reduced_subscheme {Z : Set X} (hc : IsClosed Z) :
    AlgebraicGeometry.IsReduced (reducedIdeal hc).subscheme := by
  apply +allowSynthFailures @AlgebraicGeometry.IsReduced.of_openCover
    (𝒰 := (reducedIdeal hc).subschemeCover.openCover)
  intro U
  change X.affineOpens at U
  haveI : _root_.IsReduced (Γ(X,U) ⧸ (reducedIdeal hc).ideal U) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (PrimeSpectrum.isRadical_vanishingIdeal _)
  exact inferInstanceAs (AlgebraicGeometry.IsReduced
    (Spec (.of (Γ(X,U) ⧸ (reducedIdeal hc).ideal U))))

end Jet.Stratification

end
end ConjectureE.GeometricCohomology
