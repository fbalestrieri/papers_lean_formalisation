import ConjectureE.SymmetricModels.Inertia

/-! # Unramified lifts of rational maps to proper schemes -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder ZeroCycles
namespace ConjectureE.Symmetric
open Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

variable {X Y S T U V P Q D : Scheme.{0}} {k K L B E Ω : Type}
    [Field k] [Field K] [Field L] [Field B] [Field E] [Field Ω]
    {R A : Type} [CommRing R] [CommRing A]

open DivisionTheory.Division IntermediateField
variable [CharZero k] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [IsIntegrallyClosed R] [Algebra.Smooth k R] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    (p : Y ⟶ space k) [IsProper p] (f : T ⟶ Y) [IsFinite f] [Etale f]
    (a : space L ⟶ T) (b : space K ⟶ Y)
    (ha : a ≫ f = spec (algebraMap K L) ≫ b)
    (hb : b ≫ p = spec ((algebraMap R K).comp (algebraMap k R)))

omit [Algebra R L] [IsScalarTower R K L] in
include ha hb in
theorem etale_in_fieldRange [Algebra K B] [FiniteDimensional K B] [IsGalois K B]
    [Algebra R B] [IsScalarTower R K B] (l : L →ₐ[K] B)
    (sep : ∀ i j : L →ₐ[K] B, spec i.toRingHom ≫ a = spec j.toRingHom ≫ a → i = j) :
    Algebra.Etale R (integralClosure R l.fieldRange) := by
  rw [← IsGalois.fixedField_fixingSubgroup l.fieldRange]
  apply etale_smooth k R K B
  intro q hq h₁ σ hσ
  haveI : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective ..).mpr (by
    rw [IsScalarTower.algebraMap_eq R K B]
    exact (algebraMap K B).injective.comp (IsFractionRing.injective R K))
  let C := integralClosure R B
  haveI := CurveMap.finite_integralClosure k R K B
  haveI : IsFractionRing C B := integralClosure.isFractionRing_of_finite_extension K B
  haveI : IsIntegrallyClosed C :=
    IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn _ B
  haveI := Algebra.FiniteType.isNoetherianRing k R
  haveI := Algebra.FiniteType.isNoetherianRing R C
  let c := (algebraMap R C).comp (algebraMap k R)
  let t := (actClosure R σ).toRingEquiv.toRingHom
  let g := σ.toRingEquiv.toRingHom
  let x := spec l.toRingHom ≫ a
  have hx : x ≫ f = spec (algebraMap K B) ≫ b := by
    unfold x
    rw [Category.assoc,ha,← Category.assoc,spec_comp,
      show l.toRingHom.comp (algebraMap K L) = algebraMap K B from l.comp_algebraMap]
  have hw : x ≫ f ≫ p = spec ((algebraMap C B).comp c) := by
    rw [← Category.assoc,hx,Category.assoc,hb,spec_comp]
    unfold c
    rw [← RingHom.comp_assoc,← RingHom.comp_assoc,← IsScalarTower.algebraMap_eq R K B,
      ← IsScalarTower.algebraMap_eq R C B]
  have ht : spec g ≫ x ≫ f = x ≫ f := by
    have hg : g.comp (algebraMap K B) = algebraMap K B := σ.toAlgHom.comp_algebraMap
    rw [hx,← Category.assoc,spec_comp,hg]
  have he := divisor_inertia p f x c hw q h₁ t g hσ
    (fun z => (actClosure R σ).commutes _) (fun _ => rfl) ht
  have hfix : σ.toAlgHom.comp l = l := by
    apply sep
    unfold x at he
    rw [← Category.assoc,spec_comp] at he
    exact he
  rw [IntermediateField.mem_fixingSubgroup_iff]
  rintro _ ⟨z,rfl⟩
  exact DFunLike.congr_fun hfix z

include ha hb in
theorem etale_in_field [FiniteDimensional K L]
    (sep : ∀ {B : Type} [Field B] [Algebra K B] (i j : L →ₐ[K] B),
      spec i.toRingHom ≫ a = spec j.toRingHom ≫ a → i = j) :
    Algebra.Etale R (integralClosure R L) := by
  let Ω := AlgebraicClosure K
  let B := normalClosure K L Ω
  haveI := Algebra.charZero_of_charZero k R
  haveI : CharZero K := charZero_of_injective_algebraMap
    (IsFractionRing.injective R K)
  let l : L →ₐ[K] B := (normalClosure.algHomEquiv K L Ω).symm IsAlgClosed.lift
  letI : Algebra R B := Algebra.compHom B (algebraMap R K)
  haveI : IsScalarTower R K B := .of_algebraMap_eq fun _ => rfl
  haveI : Algebra.Etale R (integralClosure R l.fieldRange) :=
    etale_in_fieldRange p f a b ha hb l sep
  let e : L ≃ₐ[K] l.fieldRange := AlgEquiv.ofInjectiveField l
  exact Algebra.Etale.of_equiv (e.symm.restrictScalars R).mapIntegralClosure

end
end ConjectureE.Symmetric
