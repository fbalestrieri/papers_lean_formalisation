import ConjectureEGeometry.ZeroCycles

/-!
# The geometric fibre used to extend a zero-cycle

For a field-valued closed immersion over `K`, base change by any field `F`
gives a closed immersion from the spectrum of the tensor product. Each maximal
quotient of the tensor product therefore gives a closed point of the base
change. The two projection formulas retain both scalar structures.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section

namespace ConjectureEGeometry.ZeroCycles.LocalizationFibre

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
variable (F : Type u) [Field F] [Algebra K F] {X : Scheme.{u}}
variable (p : X ⟶ Spec (.of K)) (i : Spec (.of L) ⟶ X)
variable (hi : i ≫ p = fieldExtensionMap (K := K) L)

/-- The projection of the affine tensor fibre to the residue-field spectrum. -/
abbrev tensorToSource : Spec (.of (F ⊗[K] L)) ⟶ Spec (.of L) :=
  Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := K) (A := F) (B := L)).toRingHom)

/-- The affine tensor fibre is the fibre product of the two field spectra. -/
theorem tensor_isPullback : IsPullback
    (Spec.map (CommRingCat.ofHom (algebraMap F (F ⊗[K] L)))) (tensorToSource (K := K) (L := L) F)
    (fieldExtensionMap (K := K) F) (fieldExtensionMap (K := K) L) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct K F L)

/-- Inclusion of the tensor fibre in the base-changed scheme. -/
def tensorImmersion : Spec (.of (F ⊗[K] L)) ⟶ scalarExtension F p :=
  pullback.lift (tensorToSource F ≫ i) (Spec.map (CommRingCat.ofHom (algebraMap F (F ⊗[K] L))))
    (by rw [Category.assoc, hi]; exact (tensor_isPullback (L := L) F).w.symm)

@[reassoc] theorem tensorImmersion_projection :
    tensorImmersion F p i hi ≫ extensionProjection F p = tensorToSource F ≫ i := pullback.lift_fst ..

@[reassoc] theorem tensorImmersion_structure :
    tensorImmersion F p i hi ≫ extensionStructure F p = Spec.map (CommRingCat.ofHom
      (algebraMap F (F ⊗[K] L))) := pullback.lift_snd ..

/-- The inclusion into `X_F` is itself the base change of the original
inclusion `i` along the projection to `X`. -/
theorem tensorImmersion_isPullback :
    IsPullback (tensorImmersion F p i hi) (tensorToSource F) (extensionProjection F p) i :=
  IsPullback.of_right (h₁₂ := extensionStructure F p) (h₂₂ := p)
    (by rw [tensorImmersion_structure, hi]; exact tensor_isPullback F)
    (tensorImmersion_projection F p i hi) (IsPullback.of_hasPullback p (fieldExtensionMap F)).flip

instance [IsClosedImmersion i] : IsClosedImmersion (tensorImmersion F p i hi) :=
  MorphismProperty.of_isPullback (tensorImmersion_isPullback F p i hi).flip inferInstance

/-- The component belonging to a field quotient is this closed immersion
with a maximal ideal as argument. The map is defined for all ideals. -/
def factorImmersion (m : Ideal (F ⊗[K] L)) :
    Spec (.of ((F ⊗[K] L) ⧸ m)) ⟶ scalarExtension F p :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m)) ≫ tensorImmersion F p i hi

instance (m : Ideal (F ⊗[K] L)) [IsClosedImmersion i] : IsClosedImmersion (factorImmersion F p i hi m) := by
  letI := IsClosedImmersion.spec_of_quotient_mk (R := .of (F ⊗[K] L)) m
  unfold factorImmersion
  infer_instance

@[reassoc] theorem factorImmersion_projection (m : Ideal (F ⊗[K] L)) :
    factorImmersion F p i hi m ≫ extensionProjection F p =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m)) ≫ tensorToSource F ≫ i := by
  rw [factorImmersion, Category.assoc, tensorImmersion_projection]

/-- Every point of the tensor component maps to the original point of `X`. -/
theorem factorImmersion_liesOver (m : Ideal (F ⊗[K] L)) (q : Spec (.of ((F ⊗[K] L) ⧸ m))) :
    extensionProjection F p (factorImmersion F p i hi m q) = i (IsLocalRing.closedPoint L) := by
  rw [← Scheme.Hom.comp_apply, factorImmersion_projection]
  exact congrArg i (Subsingleton.elim _ _)

/-- The unique point of a maximal field quotient maps to the point labelled
by that very maximal ideal in the affine tensor fibre. -/
theorem factorImmersion_apply (m : Ideal (F ⊗[K] L)) [m.IsMaximal]
    (q : Spec (.of ((F ⊗[K] L) ⧸ m))) :
    factorImmersion F p i hi m q = tensorImmersion F p i hi ⟨m, inferInstance⟩ := by
  apply congrArg (tensorImmersion F p i hi)
  apply PrimeSpectrum.ext
  let t := PrimeSpectrum.comap (Ideal.Quotient.mk m) q
  change t.asIdeal = m
  exact (Ideal.IsMaximal.eq_of_le inferInstance t.isPrime.ne_top
    (m.mk_ker.symm.trans_le (Ideal.ker_le_comap (Ideal.Quotient.mk m)))).symm

/-- Different maximal factors give different points of the base change. -/
theorem factorImmersion_distinct [IsClosedImmersion i] {m n : Ideal (F ⊗[K] L)}
    [m.IsMaximal] [n.IsMaximal] (hne : m ≠ n)
    (q : Spec (.of ((F ⊗[K] L) ⧸ m))) (r : Spec (.of ((F ⊗[K] L) ⧸ n))) :
    factorImmersion F p i hi m q ≠ factorImmersion F p i hi n r := by
  rw [factorImmersion_apply, factorImmersion_apply]
  exact fun eq ↦ hne (congrArg PrimeSpectrum.asIdeal ((tensorImmersion F p i hi).isClosedEmbedding.injective eq))

end ConjectureEGeometry.ZeroCycles.LocalizationFibre
