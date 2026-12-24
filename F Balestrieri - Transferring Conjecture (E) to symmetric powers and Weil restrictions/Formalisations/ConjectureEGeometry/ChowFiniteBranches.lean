import ConjectureEGeometry.ChowFiniteOrder

/-! # Residue-weighted lengths of finite Artinian algebras

Decompose the algebra into its local factors. The length over the local base
is the sum of the factor lengths weighted by the degrees of their residue
fields.
-/
open AlgebraicGeometry IsLocalRing
namespace ConjectureEGeometry.ChowFiniteOrder
noncomputable section
universe u v
variable (R : Type u) [CommRing R] [IsLocalRing R]

private theorem local_of_finite (B : Type*) [CommRing B] [IsLocalRing B] [Algebra R B]
    [Module.Finite R B] : IsLocalHom (algebraMap R B) := by
  apply (IsLocalRing.isLocalHom_iff_comap_closedPoint _).mpr
  apply PrimeSpectrum.ext
  exact eq_maximalIdeal (inferInstance : ((maximalIdeal B).under R).IsMaximal)

/-- The factor indexed by m contributes its multiplicity times the length of
κ(m) as an R-module. This last length is the degree over κ(R). -/
def branchSum (T : Type*) [CommRing T] [Algebra R T] [IsArtinianRing T] : ℕ∞ :=
  letI : Fintype (MaximalSpectrum T) := Fintype.ofFinite _
  ∑ m : MaximalSpectrum T, Module.length (Localization.AtPrime m.asIdeal) (Localization.AtPrime m.asIdeal) *
    Module.length R (ResidueField (Localization.AtPrime m.asIdeal))

/-- Decomposition of the length of a finite Artinian algebra over a local
base, including nonreduced algebras and inseparable residue fields. -/
theorem length_eq_branchSum (T : Type*) [CommRing T] [Algebra R T] [Module.Finite R T] [IsArtinianRing T] :
    Module.length R T = branchSum R T := by
  classical
  letI : DiscreteTopology (PrimeSpectrum T) :=
    PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero.mpr ⟨inferInstance,inferInstance⟩
  letI : Fintype (MaximalSpectrum T) := Fintype.ofFinite _
  let e := (MaximalSpectrum.toPiLocalizationEquiv T).restrictScalars R
  rw [e.toLinearEquiv.length_eq, Module.length_pi_of_fintype, branchSum]
  apply Finset.sum_congr rfl
  intro m _
  let B := Localization.AtPrime m.asIdeal
  have surj : Function.Surjective (algebraMap T B) :=
    (Function.surjective_eval m).comp e.surjective
  haveI : Module.Finite R B := Module.Finite.of_surjective (IsScalarTower.toAlgHom R T B).toLinearMap surj
  haveI := local_of_finite R B
  rw [IsLocalRing.length_restrictScalars R B B,
    Module.length_eq_of_surjective (M := ResidueField B) (residue_surjective (R := R))]

end
end ConjectureEGeometry.ChowFiniteOrder
