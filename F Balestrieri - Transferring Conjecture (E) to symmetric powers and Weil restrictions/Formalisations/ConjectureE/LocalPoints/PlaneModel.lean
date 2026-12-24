import ConjectureE.LocalPoints.GroundConstants
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Localization.Finiteness

/-! # Integral plane models of function fields -/

open Filter Polynomial
open scoped nonZeroDivisors
namespace ConjectureE.LocalPoints
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {B : Type} [CommRing B] [IsDomain B]
variable {L K : Type} [Field L] [Field K]

/-- A field generated as a field by the image of a domain is its fraction field. -/
theorem fraction_of_generators [Algebra B L]
    (hinj : Function.Injective (algebraMap B L))
    (h : ∀ F : Subfield L, (∀ a, algebraMap B L a ∈ F) → ∀ x : L, x ∈ F) :
    IsFractionRing B L := by
  let e : FractionRing B →+* L := IsFractionRing.lift hinj
  haveI := (faithfulSMul_iff_algebraMap_injective B L).mpr hinj
  apply IsFractionRing.of_field
  intro x
  obtain ⟨y,rfl⟩ := h e.fieldRange
    (fun a => ⟨algebraMap B (FractionRing B) a,IsFractionRing.lift_algebraMap hinj a⟩) x
  obtain ⟨u,v,_,hy⟩ := IsFractionRing.div_surjective B y
  refine ⟨u,v,?_⟩
  rw [← hy,map_div₀]
  simp only [e, IsFractionRing.lift_algebraMap]

omit [IsDomain B] in
theorem subfield_fractions [Algebra B K] [IsFractionRing B K] [Algebra K L]
    [Algebra B L] [IsScalarTower B K L] (F : Subfield L)
    (h : ∀ a, algebraMap B L a ∈ F) (x : K) : algebraMap K L x ∈ F := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective B x
  rw [map_div₀,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
  exact F.div_mem (h a) (h b)

/-- Clear a denominator of a primitive element and take its monogenic order.
The generator may be chosen integral even over a polynomial ring over ℤ. -/
theorem integral_model (B : Type) [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    (K : Type) [Field K] [Algebra B K] [IsFractionRing B K]
    (L : Type) [Field L] [Algebra B L] [Algebra K L] [IsScalarTower B K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    ∃ S : Subalgebra B L, IsFractionRing S L ∧ Nonempty (PowerBasis B S) := by
  have hinj : Function.Injective (algebraMap B L) := by
    rw [IsScalarTower.algebraMap_eq B K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective B K)
  haveI := (Module.isTorsionFree_iff_algebraMap_injective (R := B) (A := L)).mpr hinj
  haveI : Algebra.IsAlgebraic B L :=
    IsFractionRing.comap_isAlgebraic_iff (K := K) |>.mpr inferInstance
  obtain ⟨y,hy⟩ := Field.exists_primitive_element K L
  obtain ⟨b,hb,hz⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := B) y).exists_integral_multiple
  let S := Algebra.adjoin B ({b • y} : Set L)
  refine ⟨S,?_,⟨Algebra.adjoin.powerBasis' hz⟩⟩
  apply fraction_of_generators (show Function.Injective (algebraMap S L) from Subtype.val_injective)
  intro F h t
  have hf : ∀ a, algebraMap B L a ∈ F := fun a => h (algebraMap B S a)
  let T : IntermediateField K L := F.toIntermediateField (subfield_fractions F hf)
  have ht : IntermediateField.adjoin K {y} ≤ T := by
    rw [IntermediateField.adjoin_simple_le_iff]
    change y ∈ F
    have H : b • y ∈ F := h ⟨_,Algebra.subset_adjoin (Set.mem_singleton (b • y))⟩
    rw [Algebra.smul_def] at H
    simpa [mul_div_cancel_left₀ _ ((map_ne_zero_iff _ hinj).mpr hb)] using F.div_mem H (hf b)
  rw [hy] at ht
  exact ht (IntermediateField.mem_top : t ∈ (⊤ : IntermediateField K L))

section Polynomials

attribute [local instance] Polynomial.algebra

theorem integral_coefficients (K : Type) [Field K] [Algebra ℚ[X] K] [IsFractionRing ℚ[X] K]
    [Algebra ℤ[X] K] [IsScalarTower ℤ[X] ℚ[X] K] : IsFractionRing ℤ[X] K := by
  let M := (nonZeroDivisors ℤ).map (C : ℤ →+* ℤ[X])
  haveI : IsLocalization M ℚ[X] := Polynomial.isLocalization ℤ⁰ ℚ
  have inj : Function.Injective (algebraMap ℤ[X] K) := by
    rw [IsScalarTower.algebraMap_eq ℤ[X] ℚ[X] K]
    exact (IsFractionRing.injective ℚ[X] K).comp
      (Polynomial.map_injective _ (IsFractionRing.injective ℤ ℚ))
  apply fraction_of_generators inj
  intro F h t
  have hf : ∀ a, algebraMap ℚ[X] K a ∈ F := by
    intro a
    obtain ⟨⟨b,c⟩,he⟩ := IsLocalization.surj M a
    have hc := (IsLocalization.map_units ℚ[X] c).ne_zero
    have e := congrArg (algebraMap ℚ[X] K) he
    rw [map_mul] at e
    rw [(eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] K)).mpr hc)).mpr e,
      ← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
    exact F.div_mem (h _) (h _)
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective ℚ[X] t
  exact F.div_mem (hf a) (hf b)

theorem model_of_rational_extension (K L : Type) [Field K] [Field L]
    [Algebra ℚ[X] K] [IsFractionRing ℚ[X] K] [CharZero K]
    [Algebra K L] [FiniteDimensional K L] :
    ∃ (_ : Algebra ℤ[X] L) (S : Subalgebra ℤ[X] L),
      IsFractionRing S L ∧ Nonempty (PowerBasis ℤ[X] S) := by
  letI : Algebra ℤ[X] K := Algebra.compHom K (algebraMap ℤ[X] ℚ[X])
  haveI : IsScalarTower ℤ[X] ℚ[X] K := IsScalarTower.of_algebraMap_eq
    (R := ℤ[X]) (S := ℚ[X]) (A := K) fun _ => rfl
  haveI := integral_coefficients K
  letI : Algebra ℤ[X] L := Algebra.compHom L (algebraMap ℤ[X] K)
  haveI : IsScalarTower ℤ[X] K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ⟨inferInstance,integral_model ℤ[X] K L⟩

/-- A finite map of the affine curve to the line gives a plane order with
the same function field, defined over the integers. -/
theorem plane_model (A L : Type) [CommRing A] [IsDomain A] [Field L]
    [Algebra ℚ[X] A] [FaithfulSMul ℚ[X] A] [Module.Finite ℚ[X] A]
    [Algebra A L] [IsFractionRing A L] :
    ∃ (_ : Algebra ℤ[X] L) (S : Subalgebra ℤ[X] L),
      IsFractionRing S L ∧ Nonempty (PowerBasis ℤ[X] S) := by
  let K := FractionRing ℚ[X]
  letI : Algebra ℚ[X] L := Algebra.compHom L (algebraMap ℚ[X] A)
  haveI : IsScalarTower ℚ[X] A L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FaithfulSMul ℚ[X] L := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    ((IsFractionRing.injective A L).comp (FaithfulSMul.algebraMap_injective ℚ[X] A))
  letI : Algebra K L := FractionRing.liftAlgebra ℚ[X] L
  haveI : FiniteDimensional K L := Module.Finite.of_isLocalization ℚ[X] A ℚ[X]⁰
  exact model_of_rational_extension K L

end Polynomials

end
end ConjectureE.LocalPoints
