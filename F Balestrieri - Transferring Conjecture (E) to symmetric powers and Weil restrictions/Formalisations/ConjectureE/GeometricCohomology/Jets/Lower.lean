import ConjectureE.Projection.FiniteJets
import ConjectureE.GeometricCohomology.OpenDimension

/-! # Finding maximal independent coordinates in a fibre meeting a principal open -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open MvPolynomial
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] {A B R : Type}
  [CommRing A] [CommRing B] [CommRing R] {ι : Type} {n m d r : ℕ}

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ProjectiveSpace
open ConjectureEGeometry.AuxiliaryProduct
attribute [local instance] MvPolynomial.gradedAlgebra

open Hypersurface AlgebraicIndependent Cardinal
open scoped nonZeroDivisors

variable [Algebra k A] [Algebra.FiniteType k A]

theorem away_dim (k : Type) [Field k] [Algebra k A] [Algebra.FiniteType k A]
    [IsDomain A] {a : A} (ha : a ≠ 0) : ringKrullDim (Localization.Away a) = ringKrullDim A := by
  let L := Localization.Away a
  haveI : IsDomain L := IsLocalization.isDomain_of_le_nonZeroDivisors L (M := Submonoid.powers a)
    (by rintro _ ⟨n,rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ ha))
  haveI : LocallyOfFiniteType (sp (algebraMap k A)) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  haveI : IsOpenImmersion (sp (algebraMap A L)) := IsOpenImmersion.of_isLocalization a
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact open_dimension (sp (algebraMap k A)) (sp (algebraMap A L))

end
end ConjectureE.GeometricCohomology.Jet
