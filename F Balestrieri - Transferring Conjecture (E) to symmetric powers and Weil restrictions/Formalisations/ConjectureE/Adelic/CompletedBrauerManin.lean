import ConjectureE.Adelic.UniformEvaluation
import ConjectureE.Adelic.CanonicalInvariants
import ConjectureE.SheafLift.AffineLineBrauer

/-! # The completed Brauer–Manin map over a number field -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter NumberField
open ConjectureEGeometry.EtaleBrauer

namespace ConjectureE.GeometricModels
open Adelic Brauer

theorem local_line {k : Type} [Field k] [NumberField k] (v : Place k) :
    LineAgreement v.FieldAt :=
  SheafLift.line_agreement_charZero v.FieldAt

end ConjectureE.GeometricModels

namespace ConjectureE.Adelic
open ZeroCycle Infinitesimal SheafLift Lifting Arithmetic GeometricModels
noncomputable section

set_option maxHeartbeats 990000
set_option synthInstance.maxHeartbeats 85000

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
    (p : X ⟶ space k) [IsProper p]

/-- The Brauer–Manin map on the product of the completions of the
modified local Chow groups. -/
def completedBrauerManin : (∀ v, ModCompletion (Local p v)) →+ Brauer.Br X →+ QModZ :=
  brauerManin p local_line (canonical k) (finite_evaluation p)

theorem completedBrauerManin_targets (t : Points p) (b : Brauer.Br X) :
    completedBrauerManin p (residues (targets p t)) b =
      ∑ᶠ v, canonical k v (brauerPullback ((t v).val ≫ projection v.FieldAt p) b) :=
  brauerManin_targets p local_line (canonical k) (finite_evaluation p) t b

end
end ConjectureE.Adelic
