import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.AdjoinRoot

/-! # Finite flat covers defined by monic polynomials

For a monic polynomial f over R, the coordinate ring of its zero locus has the
power basis indexed by `Fin f.natDegree`. Positive degree makes the finite
flat projection onto Spec R surjective.
-/

open CategoryTheory AlgebraicGeometry
open scoped Polynomial

namespace ConjectureEGeometry
namespace AffineCover

universe u
variable {R : Type u} [CommRing R] (f : R[X])

/-- Projection from the affine zero locus of one polynomial. -/
noncomputable def projection : Spec (.of (AdjoinRoot f)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (AdjoinRoot f)))

/-- The coordinate ring is free with basis `1,X,…,X^(deg f−1)`. -/
noncomputable def powerBasis (hf : f.Monic) :
    Module.Basis (Fin f.natDegree) R (AdjoinRoot f) :=
  AdjoinRoot.powerBasisAux' hf

/-- Every monic affine chart of positive degree is a finite flat
surjection of schemes, including charts over rings with nilpotents. -/
theorem finite_flat_surjective (hf : f.Monic) (positive : 0 < f.natDegree) :
    IsFinite (projection f) ∧ Flat (projection f) ∧ Surjective (projection f) := by
  constructor
  · apply (IsFinite.SpecMap_iff _).mpr
    exact RingHom.finite_algebraMap.mpr hf.finite_adjoinRoot
  · apply (flat_and_surjective_SpecMap_iff _).mpr
    apply RingHom.faithfullyFlat_algebraMap_iff.mpr
    letI : Nonempty (Fin f.natDegree) := ⟨⟨0, positive⟩⟩
    exact Module.FaithfullyFlat.of_linearEquiv R _ (powerBasis f hf).repr

end AffineCover
end ConjectureEGeometry
