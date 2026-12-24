import Transfer.WeilBrauerIsomorphism
import Transfer.WeilPrimaryAfter

/-! # Theorem 1.3. Conjecture (E) for Weil restrictions

The result covers every finite extension of k, including those splitting
the tensor algebra. The point criterion and finiteness of the Brauer
quotient are proved independently before applying Propositions 4.3–4.4.
-/

open AlgebraicGeometry CategoryTheory
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ProjectiveWeil
namespace ConjectureE.Transfer
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type) [Field k] [NumberField k] {K : Type} [Field K] [NumberField K]
    [Algebra k K] [Module.Finite k K] {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) [IsProper p]

/-- Theorem 1.3. -/
theorem theorem_1_3 : WeilRestrictions k p := by
  intro hp hE fin d i _ _
  let b := Module.finBasis k K
  exact exact_after_of_primary_approximation (structureMap b p (i := i))
    (weil_variety (k := k) p hp i) (Weil.finite_after b p i hp fin)
    (Weil.primary_of_exact b p i hp hE fin)

end
end ConjectureE.Transfer
