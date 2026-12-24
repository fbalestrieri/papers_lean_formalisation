import ConjectureEGeometry.Localization

/-! # Field factors and the Chinese remainder theorem for a tensor product

A list of field quotients is complete if it accounts for every compatible
embedding of the old field in a finite extension of the new one. It has
no duplicates if an intertwining map between two quotients forces equality
of their indices.
-/

open ConjectureEGeometry.ZeroCycles.Localization
open scoped TensorProduct
namespace ConjectureE.TensorFactors
noncomputable section

variable {k K F : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
    {J : Type} {L : J → Type} [∀ i, Field (L i)] [∀ i, Algebra F (L i)]
    (q : ∀ i, F ⊗[k] K →ₐ[F] L i) (hs : ∀ i, Function.Surjective (q i))

def factor (i : J) : Factor k F K :=
  ⟨RingHom.ker (q i), RingHom.ker_isMaximal_of_surjective _ (hs i)⟩

theorem factor_injective
    (sep : ∀ i j (e : L i →ₐ[F] L j),
      (∀ x : K, e (q i (1 ⊗ₜ x)) = q j (1 ⊗ₜ x)) → i = j) :
    Function.Injective (factor q hs) := by
  intro i j h
  have H : RingHom.ker (q i).toRingHom ≤ RingHom.ker (q j).toRingHom :=
    (congrArg MaximalSpectrum.asIdeal h).le
  apply sep i j (AlgHom.liftOfSurjective (q i) (hs i) (q j) H)
  intro x
  exact DFunLike.congr_fun (AlgHom.liftOfSurjective_comp (q i) (hs i) (q j) H) (1 ⊗ₜ x)

theorem tensor_hom_ext {E : Type} [Field E] [Algebra F E] {f g : F ⊗[k] K →ₐ[F] E}
    (h : ∀ x : K, f (1 ⊗ₜ x) = g (1 ⊗ₜ x)) : f = g := by
  letI : Algebra k E := ((algebraMap F E).comp (algebraMap k F)).toAlgebra
  letI : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply Algebra.TensorProduct.ext'
  intro a x
  have H : a ⊗ₜ[k] x = a • ((1 : F) ⊗ₜ[k] x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [H,map_smul,map_smul,h]

variable [Module.Finite k K]

theorem factor_surjective
    (full : ∀ (E : Type) [Field E] [Algebra F E] [Module.Finite F E] (φ : K →+* E),
      (∀ a : k, φ (algebraMap k K a) = algebraMap F E (algebraMap k F a)) →
      ∃ i : J, ∃ e : L i →ₐ[F] E, ∀ x : K, e (q i (1 ⊗ₜ x)) = φ x) :
    Function.Surjective (factor q hs) := by
  intro j
  let E := FactorField k F K j
  let π : F ⊗[k] K →ₐ[F] E := Ideal.Quotient.mkₐ F j.asIdeal
  let φ : K →+* E := π.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  have H (a : k) : φ (algebraMap k K a) = algebraMap F E (algebraMap k F a) := by
    change π (1 ⊗ₜ[k] algebraMap k K a) = _
    rw [← Algebra.TensorProduct.algebraMap_apply',
      IsScalarTower.algebraMap_apply k F (F ⊗[k] K), π.commutes]
  obtain ⟨i,e,he⟩ := full E φ H
  have h : e.comp (q i) = π := tensor_hom_ext he
  refine ⟨i, MaximalSpectrum.ext ?_⟩
  ext x
  change x ∈ RingHom.ker (q i) ↔ x ∈ j.asIdeal
  rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
  change q i x = 0 ↔ π x = 0
  rw [← h, AlgHom.comp_apply]
  exact (map_eq_zero_iff e e.injective).symm

end
end ConjectureE.TensorFactors
