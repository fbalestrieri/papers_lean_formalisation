import ConjectureE.Adelic.CompletedBrauerManin

/-! # Lifting orthogonal adelic classes to the completed Chow group -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter NumberField
open ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.Adelic
open ZeroCycle Infinitesimal SheafLift Lifting Arithmetic GeometricModels
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 990000
set_option synthInstance.maxHeartbeats 85000

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
    (p : X ⟶ space k) [IsProper p]

/-- The lifting assertion of Conjecture (E) with the actual completed
Brauer–Manin map on the product of the modified local Chow groups. -/
def LiftingAssertion : Prop :=
  ∀ u : ∀ v, ModCompletion (Local p v), completedBrauerManin p u = 0 →
    ∃ a : ModCompletion (CH0 p), diagonal p a = u

end
end ConjectureE.Adelic
