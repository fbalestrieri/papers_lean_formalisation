import Mathlib.RingTheory.Ideal.Colon

/-! # Killing lifting obstructions by polynomial projections -/

namespace ConjectureE.GeometricCohomology.Lefschetz
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

variable {R M B E I A : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup B] [Module R B] [AddCommGroup E] [Module R E]
    [CommRing A]

/-- Multiplication by g on the coefficient module B factors through a
finite free module over A. -/
def FactorsFree (A : Type) [CommRing A] (B : Type) [AddCommGroup B] [Module R B] [Module A B]
    (g : R) : Prop :=
  ∃ (d : ℕ) (u : Fin d → B →ₗ[A] A) (v : Fin d → B),
    ∀ b : B, g • b = ∑ a, u a b • v a

end
end ConjectureE.GeometricCohomology.Lefschetz
