import ConjectureEGeometry.WeilEvaluation
import ConjectureEGeometry.ChowGroup

/-! # Descent of proper pushforward to Chow groups

`PushRespects` states that the pushforward of each cycle rationally equivalent
to zero is again rationally equivalent to zero.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureEGeometry.WeilEvaluation
open ZeroCycles ZeroCycles.Localization Chow PrincipalBaseChange
noncomputable section
universe u

variable {X Y : Scheme.{u}} (e : X ⟶ Y) [IsProper e]

/-- The usual rational-equivalence condition for proper pushforward. -/
def PushRespects : Prop := rationalEquivalence X ≤ (rationalEquivalence Y).comap (pushforward e)

end
end ConjectureEGeometry.WeilEvaluation
