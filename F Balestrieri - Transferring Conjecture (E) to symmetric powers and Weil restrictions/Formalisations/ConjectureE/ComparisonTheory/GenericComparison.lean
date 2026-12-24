import ConjectureE.ComparisonTheory.ProjectionTheorem
import ConjectureE.ComparisonTheory.TransferEffaceable

/-! # Comparing the integral quotient and the torsion modulo constants after generic effacement -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ComplexPoints

namespace ConjectureE.ComparisonTheory
open GeometricCohomology GeometricCohomology.Node GeometricCohomology.Node.Cohomology GeometricCohomology.Jet.Analytification GeometricCohomology.Lefschetz.Analytic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 760000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {m n r : ℕ}

open ProjectiveSpace SheafLift Infinitesimal
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.KummerSequence
open ConjectureEGeometry.ZeroCycles
open Adelic ZeroCycle GeometricCohomology.Jet EtaleScheme

theorem GenericEffacement.local_vanish (h : GenericEffacement n r)
    (p : X ⟶ Spec CField) [Smooth p] : Effaceable p n r :=
  Transfer.effaceable projection_test h p

end
end ConjectureE.ComparisonTheory
