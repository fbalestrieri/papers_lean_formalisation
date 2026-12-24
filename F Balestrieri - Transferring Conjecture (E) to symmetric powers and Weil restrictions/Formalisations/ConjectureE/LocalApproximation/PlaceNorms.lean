import ConjectureE.Core.GeometricIdentity
import ConjectureE.FinitePlaces.InducedPlace
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-! # Extended absolute values on the completions of a number field -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField

namespace ConjectureE
open ZeroCycle Adelic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace LocalApproximation
open FinitePlaces

variable {K : Type} [Field K] [NumberField K] {v : Place K}

/-- Use the norm from the adic completion at a finite place. -/
def placeAbs : (v : Place K) → AbsoluteValue v.FieldAt ℝ
  | .finite u => NormedField.toAbsoluteValue (FinitePlaces.Completion u)
  | .real _ _ => NormedField.toAbsoluteValue ℝ
  | .complex _ _ => NormedField.toAbsoluteValue ℂ

scoped instance normedAt (v : Place K) : NormedField v.FieldAt :=
  (placeAbs v).toNormedField

end LocalApproximation
end
end ConjectureE
