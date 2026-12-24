import ConjectureE.Core.ZeroCycle
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Fundamental cycles of finite schemes

In the affine case the multiplicity at a prime is the length of the
local ring. Its contribution to the degree is the dimension of that
local factor as a vector space over the base field.
-/

open AlgebraicGeometry CategoryTheory
noncomputable section

namespace ConjectureE

universe u

/-- Over a local K-algebra every simple factor is the residue field. -/
theorem length_over_field (K R M : Type u) [Field K] [CommRing R] [IsLocalRing R]
    [Algebra K R] [AddCommGroup M] [Module R M] [kM : Module K M] [IsScalarTower K R M]
    (h : IsFiniteLength R M) :
    Module.length K M = Module.length R M * Module.length K (IsLocalRing.ResidueField R) := by
  revert kM
  induction h with
  | of_subsingleton =>
    intro _ _
    rw [Module.length_eq_zero, Module.length_eq_zero, zero_mul]
  | @of_simple_quotient M _ _ N hq _ ih =>
    intro _ _
    have hsimple : Module.length K (M ⧸ N) = Module.length K (IsLocalRing.ResidueField R) := by
      obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hq
      obtain rfl := IsLocalRing.eq_maximalIdeal hI
      exact (e.restrictScalars K).length_eq
    rw [Module.length_eq_add_of_exact N.subtype N.mkQ N.subtype_injective
      N.mkQ_surjective (LinearMap.exact_subtype_mkQ N)]
    rw [Module.length_eq_add_of_exact (N.subtype.restrictScalars K) (N.mkQ.restrictScalars K)
      N.subtype_injective N.mkQ_surjective (LinearMap.exact_subtype_mkQ N)]
    rw [hsimple, Module.length_eq_one R (M ⧸ N), add_mul, one_mul, ih]

theorem local_finrank (K R : Type u) [Field K] [CommRing R] [IsLocalRing R]
    [Algebra K R] [Module.Finite K R] :
    Module.finrank K R =
      (Module.length R R).toNat * Module.finrank K (IsLocalRing.ResidueField R) := by
  letI : IsArtinianRing R := IsArtinianRing.of_finite K R
  have h := length_over_field K R R
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)
  rw [Module.length_eq_finrank, Module.length_eq_finrank K (IsLocalRing.ResidueField R)] at h
  simpa only [ENat.toNat_mul, ENat.toNat_coe] using congrArg ENat.toNat h

theorem fieldDegree_algebraMap (K L : Type u) [Field K] [Field L] [Algebra K L] :
    fieldDegree (algebraMap K L) = Module.finrank K L := by
  unfold fieldDegree
  rw [toAlgebra_algebraMap]

namespace ZeroCycle

variable (K A : Type u) [Field K] [CommRing A] [Algebra K A]

/-- The structure map of an affine K-scheme. -/
def toBase : Spec (.of A) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K A))

theorem degree_affine_point (q : PrimeSpectrum A) (hq : IsClosed {q}) :
    degree (toBase K A) (point ⟨q, hq⟩) = Module.finrank K q.asIdeal.ResidueField := by
  let e := Scheme.Spec.residueFieldIso (CommRingCat.of A) q
  have he : fieldDegree e.inv.hom = 1 :=
    fieldDegree_eq_one _ (ConcreteCategory.bijective_of_isIso e.inv)
  rw [degree_point, residueMap, ← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField,
    Category.assoc, toBase, Spec.preimage_comp, Spec.preimage_map, Spec.preimage_comp,
    Spec.preimage_map, Spec.preimage_map]
  change (fieldDegree (e.inv.hom.comp ((algebraMap A q.asIdeal.ResidueField).comp
    (algebraMap K A))) : ℤ) = _
  rw [fieldDegree_comp, he, mul_one, ← IsScalarTower.algebraMap_eq]
  exact congrArg Nat.cast (fieldDegree_algebraMap K q.asIdeal.ResidueField)

variable [IsArtinianRing A]

/-- The fundamental cycle of an Artinian affine scheme, including the
scheme-theoretic multiplicities of its possibly nonreduced local factors. -/
def fundamental : ZeroCycle (Spec (.of A)) :=
  letI := Fintype.ofFinite (PrimeSpectrum A)
  ∑ q : PrimeSpectrum A,
    let R := Localization.AtPrime q.asIdeal
    (Module.length R R).toNat •
      point (X := Spec (.of A)) ⟨q, (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mpr
        (IsArtinianRing.isMaximal_of_isPrime q.asIdeal)⟩

theorem degree_fundamental [Module.Finite K A] :
    degree (toBase K A) (fundamental A) = Module.finrank K A := by
  letI := Fintype.ofFinite (PrimeSpectrum A)
  rw [IsArtinianRing.finrank_eq_sum_primeSpectrum A K, Nat.cast_sum]
  unfold fundamental
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro q _
  let R := Localization.AtPrime q.asIdeal
  haveI : Module.Finite K R :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom K A R).toLinearMap
      (IsArtinianRing.localization_surjective q.asIdeal.primeCompl R)
  rw [map_nsmul, degree_affine_point, nsmul_eq_mul, local_finrank K R, Nat.cast_mul]

end ZeroCycle
end ConjectureE
