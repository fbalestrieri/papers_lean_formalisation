import ConjectureE.Adelic.CompletedBrauerManin

/-! # Orthogonality in the product of uncompleted local Chow groups -/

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

/-- The orthogonal subgroup of the product of the uncompleted local groups. -/
abbrev ordinaryKernel := orthogonal (completedBrauerManin p)

end
end ConjectureE.Adelic
