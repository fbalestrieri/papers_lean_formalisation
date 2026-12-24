import ConjectureEGeometry.ChowPrincipalPushOnCurves
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Flat.TorsionFree

/-! # Krull dimension of the affine line -/
open CategoryTheory AlgebraicGeometry Polynomial UniqueFactorizationMonoid
open ConjectureEGeometry.ChowPrincipalNorm ConjectureEGeometry.ZeroCycles ConjectureEGeometry.Chow
namespace ConjectureEGeometry.PrincipalDegree
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable (k : Type u) [Field k]
attribute [local instance] Ideal.Quotient.field

theorem polynomialDimension : ringKrullDim k[X] = 1 := by simp

end
end ConjectureEGeometry.PrincipalDegree
