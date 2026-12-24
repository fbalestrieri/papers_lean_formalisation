import ConjectureEGeometry.AffineCover
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Etale.StandardEtale

/-! # The derivative criterion for a monogenic étale algebra

For a monic polynomial whose derivative is invertible in the quotient,
localization at the derivative gives a standard étale presentation of the
quotient itself.
-/

open CategoryTheory AlgebraicGeometry Polynomial
open scoped Polynomial
noncomputable section

namespace ConjectureEGeometry.EtaleCharts

universe u
variable {R : Type u} [CommRing R] {f : R[X]}

/-- Localizing the monic quotient at its derivative is standard étale.
If the derivative already is a unit, this is the original quotient. -/
theorem etale_of_derivative_unit (hf : f.Monic) (hu : IsUnit (AdjoinRoot.mk f f.derivative)) :
    Etale (AffineCover.projection f) := by
  let P : StandardEtalePair R :=
    ⟨f, hf, f.derivative, 1, 0, 1, by simp⟩
  let e : P.Ring ≃ₐ[R] AdjoinRoot f := P.equivAwayAdjoinRoot.trans
    ((IsLocalization.atUnit (AdjoinRoot f) (Localization.Away (AdjoinRoot.mk f f.derivative))
      (AdjoinRoot.mk f f.derivative) hu).symm.restrictScalars R)
  apply (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
  apply RingHom.etale_algebraMap.mpr
  exact Algebra.Etale.of_equiv e

end ConjectureEGeometry.EtaleCharts
