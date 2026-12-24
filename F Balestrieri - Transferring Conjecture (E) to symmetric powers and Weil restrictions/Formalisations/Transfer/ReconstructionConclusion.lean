import Transfer.ReconstructionModels
import Transfer.PushdownExact

/-! # Theorem 1.2 on all smooth projective models of symmetric powers -/

open AlgebraicGeometry CategoryTheory NumberField
namespace ConjectureE.Transfer
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000

/-- Under the hypotheses on X, every smooth projective model of its
positive symmetric powers satisfies Conjecture (E) after every finite
extension of the number field. -/
theorem theorem_1_2 {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of k)) [IsProper p] : SymmetricPowers p := by
  intro hp hE fin m _ Y q _ hq model
  have app : PrimaryPointApproximation q := by
    apply Birational.approximation_of_reference hp
    intro x n P hP L _ _ _ _
    exact proposition_4_2 hp hE fin hq model x n P hP
  exact exact_after_of_primary_approximation q hq (symmetric_finite hp fin hq model) app

end
end ConjectureE.Transfer
