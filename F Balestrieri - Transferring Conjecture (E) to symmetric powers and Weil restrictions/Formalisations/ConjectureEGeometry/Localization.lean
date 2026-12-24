import ConjectureEGeometry.LocalizationFibre
import Mathlib.RingTheory.Etale.Field

/-! # Localization of zero-cycles in characteristic zero

The fibre of a closed point of residue field `L` under the extension `F/K`
is `Spec (F ⊗[K] L)`. Its residue fields are the maximal quotients of this
finite étale algebra. All local lengths are one and the sum of their degrees
is the original point degree.
-/
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace ConjectureEGeometry.ZeroCycles.Localization
noncomputable section
universe u

section Tensor
variable (K F L : Type u) [Field K] [CharZero K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] [Module.Finite K L]

/-- The tensor algebra is finite étale over the new coefficient field. -/
theorem tensor_etale : Algebra.Etale F (F ⊗[K] L) := by
  letI : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  letI : Algebra.Etale K L := { finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance }
  infer_instance

omit [CharZero K] in
private theorem tensor_artinian : IsArtinianRing (F ⊗[K] L) :=
  isArtinian_of_tower F inferInstance

private theorem tensor_reduced : IsReduced (F ⊗[K] L) := by
  letI := tensor_etale K F L
  exact Algebra.FormallyUnramified.isReduced_of_field F _

/-- The index consists of the maximal ideals themselves. -/
abbrev Factor := MaximalSpectrum (F ⊗[K] L)

abbrev FactorField (j : Factor K F L) := (F ⊗[K] L) ⧸ j.asIdeal

noncomputable instance factorField (j : Factor K F L) : Field (FactorField K F L j) := Ideal.Quotient.field _

instance factorsFinite : Finite (Factor K F L) := by
  letI := tensor_artinian K F L
  infer_instance

noncomputable instance factorsFintype : Fintype (Factor K F L) := Fintype.ofFinite _

/-- Chinese remainder decomposition, indexed by the geometric fibre's closed points. -/
def tensorEquiv : (F ⊗[K] L) ≃ₐ[F] ((j : Factor K F L) → FactorField K F L j) := by
  letI := tensor_artinian K F L
  letI := tensor_reduced K F L
  exact (IsArtinianRing.equivPi (F ⊗[K] L)).restrictScalars F

theorem sum_factor_degrees : ∑ j : Factor K F L, Module.finrank F (FactorField K F L j) = Module.finrank K L := by
  calc
    _ = Module.finrank F ((j : Factor K F L) → FactorField K F L j) := (Module.finrank_pi_fintype F).symm
    _ = Module.finrank F (F ⊗[K] L) := (tensorEquiv K F L).toLinearEquiv.finrank_eq.symm
    _ = _ := Module.finrank_baseChange ..

end Tensor

def fieldPoint (E : Type u) [Field E] : ClosedPoint (Spec (.of E)) :=
  rationalClosedPoint (𝟙 _) (𝟙 _) (Category.id_comp _)

theorem degree_field_point (F E : Type u) [Field F] [Field E] [Algebra F E] [Module.Finite F E] :
    degree (fieldExtensionMap (K := F) E) (point (fieldPoint E)) = (Module.finrank F E : ℤ) := by
  let y := fieldPoint E
  have hy : (pointDegree (𝟙 _) y : ℤ) = 1 :=
    (degree_point (𝟙 _) y).symm.trans (rationalPoint_degree (𝟙 _) (𝟙 _) (Category.id_comp _))
  have he : baseFieldMap (fieldExtensionMap (K := F) E) y =
      CommRingCat.ofHom (algebraMap F E) ≫ baseFieldMap (𝟙 _) y := by
    apply Spec.map_injective
    simp only [baseFieldMap, Spec.map_preimage, Spec.map_comp, Category.comp_id, fieldExtensionMap]
  rw [degree_point]
  change (fieldDegree (baseFieldMap _ y).hom : ℤ) = _
  rw [he]
  change (fieldDegree ((baseFieldMap (𝟙 _) y).hom.comp (algebraMap F E)) : ℤ) = _
  rw [fieldDegree_comp, fieldDegree_algebraMap, Nat.cast_mul]
  change _ * (pointDegree (𝟙 _) y : ℤ) = _
  rw [hy, mul_one]

/-- A closed immersion induces an isomorphism of residue fields at each point. -/
theorem multiplicity_closedImmersion {Y Z : Scheme.{u}} (i : Y ⟶ Z) [IsClosedImmersion i] (y : ClosedPoint Y) :
    multiplicity i y = 1 := by
  let r := i.residueFieldMap y.val
  have surj : Function.Surjective r := by
    have H : Function.Surjective (Z.residue (i y.val) ≫ i.residueFieldMap y.val) := by
      rw [Scheme.residue_residueFieldMap]
      exact (Y.residue_surjective _).comp (i.stalkMap_surjective _)
    exact fun a => by obtain ⟨b, hb⟩ := H a; exact ⟨Z.residue _ b, hb⟩
  letI := r.hom.toAlgebra
  exact Module.finrank_of_bijective_algebraMap ⟨r.hom.injective, surj⟩

theorem degree_point_of_immersion {Y : Scheme.{u}} {F E : Type u} [Field F] [Field E]
    [Algebra F E] [Module.Finite F E] (p : Y ⟶ Spec (.of F)) [LocallyOfFiniteType p]
    (i : Spec (.of E) ⟶ Y) [IsClosedImmersion i] (hi : i ≫ p = fieldExtensionMap E) :
    degree p (point (imagePoint i (fieldPoint E))) = (Module.finrank F E : ℤ) := by
  have d := DFunLike.congr_fun (degree_pushforward i p) (point (fieldPoint E))
  rw [AddMonoidHom.comp_apply, pushforward_point, multiplicity_closedImmersion, one_smul] at d
  rw [d]
  convert degree_field_point F E using 1
  rw [degree_point, degree_point, hi]

section Cycles
variable {K L : Type u} [Field K] [CharZero K] [Field L] [Algebra K L] [Module.Finite K L]
    (F : Type u) [Field F] [Algebra K F] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    (i : Spec (.of L) ⟶ X) [IsClosedImmersion i] (hi : i ≫ p = fieldExtensionMap L)

/-- The factor indexed by `m` occurs with coefficient one, since the finite
étale fibre is a product of fields. -/
def fibreCycle [CharZero K] : Cycle (scalarExtension F p) :=
  ∑ j : Factor K F L, point (imagePoint (LocalizationFibre.factorImmersion F p i hi j.asIdeal)
    (fieldPoint (FactorField K F L j)))

variable [LocallyOfFiniteType p]

/-- Flat pullback of a closed point to the spectrum of an arbitrary field
extension of the characteristic-zero ground field. -/
def localizePoint (x : ClosedPoint X) : Cycle (scalarExtension F p) := by
  letI : Algebra K (X.residueField x.val) := (baseFieldMap p x).hom.toAlgebra
  letI : Module.Finite K (X.residueField x.val) := baseFieldMap_finite p x
  letI := isClosed_singleton_iff_isClosedImmersion.mp x.property
  exact fibreCycle (L := X.residueField x.val) F p (X.fromSpecResidueField x.val) (Spec.map_preimage _).symm

/-- Localization on actual zero-cycles extends the construction on closed
points additively. The extension `F/K` can be a completion. -/
def localize : Cycle X →+ Cycle (scalarExtension F p) := FreeAbelianGroup.lift (localizePoint F p)

@[simp] theorem localize_point (x : ClosedPoint X) : localize F p (point x) = localizePoint F p x :=
  FreeAbelianGroup.lift_apply_of _ _

end Cycles

end
end ConjectureEGeometry.ZeroCycles.Localization
