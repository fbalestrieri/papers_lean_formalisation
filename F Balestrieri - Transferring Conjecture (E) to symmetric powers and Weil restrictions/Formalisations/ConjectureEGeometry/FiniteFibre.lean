import ConjectureEGeometry.Localization
import Mathlib.RingTheory.LocalRing.Length

/-! # Degrees of finite fibres, with multiplicity

The multiplicity of a point of a finite scheme is the length of its local
ring. Its residue degree times this length is its contribution to the degree.
-/

open CategoryTheory AlgebraicGeometry
open ConjectureEGeometry.ZeroCycles
namespace ConjectureEGeometry.PrincipalDegree
noncomputable section
universe u

variable (k A : Type u) [Field k] [CommRing A] [Algebra k A] [Module.Finite k A]

/-- The residue field of a finite local algebra accounts for the dimension of
one composition factor. -/
theorem local_finrank (B : Type u) [CommRing B] [IsLocalRing B] [Algebra k B]
    [Module.Finite k B] : Module.finrank k B =
      (Module.length B B).toNat * Module.finrank k (IsLocalRing.ResidueField B) := by
  have h := IsLocalRing.length_restrictScalars k B B
  rw [← Module.length_eq_of_surjective (M := IsLocalRing.ResidueField B)
    (IsLocalRing.residue_surjective (R := k)), Module.length_eq_finrank,
    Module.length_eq_finrank] at h
  simpa using congrArg ENat.toNat h

abbrev LocalFactor (m : MaximalSpectrum A) := Localization.AtPrime m.asIdeal

abbrev Residue (m : MaximalSpectrum A) := A ⧸ m.asIdeal

attribute [local instance] Ideal.Quotient.field

variable {A} in
/-- The length at the given closed point, including nilpotents. -/
def multiplicity (m : MaximalSpectrum A) : ℕ :=
  (Module.length (LocalFactor A m) (LocalFactor A m)).toNat

/-- The finite set of points of the Artinian fibre. -/
def points : Finset (MaximalSpectrum A) := by
  letI : IsArtinianRing A := isArtinian_of_tower k inferInstance
  letI : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  exact Finset.univ

/-- The weighted sum of residue degrees recovers the full vector-space
rank, even for inseparable residue fields and nonreduced fibres. -/
theorem sum_multiplicity_residueDegree :
    ∑ m ∈ points k A, multiplicity m * Module.finrank k (Residue A m) = Module.finrank k A := by
  classical
  letI : IsArtinianRing A := isArtinian_of_tower k inferInstance
  letI : DiscreteTopology (PrimeSpectrum A) :=
    PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero.mpr ⟨inferInstance, inferInstance⟩
  letI : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  let e := (MaximalSpectrum.toPiLocalizationEquiv A).restrictScalars k
  have surjective (m : MaximalSpectrum A) : Function.Surjective (algebraMap A (LocalFactor A m)) := by
    change Function.Surjective ((fun z : MaximalSpectrum.PiLocalization A => z m) ∘ e)
    exact (Function.surjective_eval m).comp e.surjective
  letI (m : MaximalSpectrum A) : Module.Finite k (LocalFactor A m) :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom k A (LocalFactor A m)).toLinearMap (surjective m)
  change ∑ m : MaximalSpectrum A, _ = _
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro m _
  rw [local_finrank k (LocalFactor A m)]
  congr 1
  let g : Residue A m →ₐ[k] m.asIdeal.ResidueField := IsScalarTower.toAlgHom k _ _
  exact (AlgEquiv.ofBijective g m.asIdeal.bijective_algebraMap_quotient_residueField).toLinearEquiv.finrank_eq

variable {Y : Scheme.{u}} (i : Spec (.of A) ⟶ Y) [IsClosedImmersion i]

/-- The residue field at a point of the fibre defines a closed point of the
ambient scheme. -/
def residueImmersion (m : MaximalSpectrum A) : Spec (.of (Residue A m)) ⟶ Y :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m.asIdeal)) ≫ i

instance (m : MaximalSpectrum A) : IsClosedImmersion (residueImmersion A i m) := by
  letI := IsClosedImmersion.spec_of_quotient_mk (R := .of A) m.asIdeal
  unfold residueImmersion
  infer_instance

/-- The effective zero-cycle associated with an embedded finite scheme. -/
def fibreCycle : ZeroCycles.Cycle Y :=
  ∑ m ∈ points k A, multiplicity m • point (imagePoint (residueImmersion A i m)
    (Localization.fieldPoint (Residue A m)))

variable (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q]

/-- Length-weighted degree of the actual zero-cycle of a finite closed
subscheme of a scheme locally of finite type over a field. -/
theorem degree_fibreCycle (hi : i ≫ q = Spec.map (CommRingCat.ofHom (algebraMap k A))) :
    degree q (fibreCycle k A i) = (Module.finrank k A : ℤ) := by
  rw [← sum_multiplicity_residueDegree k A, fibreCycle, map_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro m _
  have h : residueImmersion A i m ≫ q = fieldExtensionMap (K := k) (Residue A m) := by
    rw [residueImmersion, Category.assoc, hi, ← Spec.map_comp]
    rfl
  rw [map_nsmul, Localization.degree_point_of_immersion q (residueImmersion A i m) h,
    nsmul_eq_mul, Nat.cast_mul]

end
end ConjectureEGeometry.PrincipalDegree
