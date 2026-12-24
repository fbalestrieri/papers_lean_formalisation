import ConjectureEGeometry.ChowNormalization
import ConjectureEGeometry.ChowFiniteBranches

/-! # Normalization of the stalks of a curve

The integral closure in the function field is finite at every point of an
integral curve locally of finite type over a characteristic-zero field. Thus
the local length computation applies to its actual normalization.
-/
open AlgebraicGeometry CategoryTheory
open scoped nonZeroDivisors
namespace ConjectureEGeometry.ChowFiniteOrder
noncomputable section
universe u v w
variable {A : Type u} [CommRing A] [IsDomain A] (T : Type v) [CommRing T] [Algebra A T]
  (L : Type w) [Field L] [Algebra A L] [IsFractionRing A L] [Algebra T L] [IsScalarTower A T L]

abbrev normalizationInclusion : (integralClosure A L) →ₐ[A] (integralClosure T L) :=
  Subalgebra.inclusion (show integralClosure A L ≤ (integralClosure T L).restrictScalars A from fun _ hx => hx.tower_top)

abbrev normalizationAlgebra : Algebra (integralClosure A L) (integralClosure T L) :=
  (normalizationInclusion T L).toRingHom.toAlgebra

attribute [local instance] normalizationAlgebra

omit [IsDomain A] in
theorem normalization_isLocalization (M : Submonoid A) (hn : M ≤ A⁰) [IsLocalization M T] :
    IsLocalization (Algebra.algebraMapSubmonoid (integralClosure A L) M) (integralClosure T L) := by
  let B := integralClosure A L
  let C := integralClosure T L
  haveI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower B C L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsLocalization (Algebra.algebraMapSubmonoid L M) L :=
    IsLocalization.of_le_isUnit (by
      rintro _ ⟨x,hx,rfl⟩
      exact IsLocalization.map_units L (⟨x,hn hx⟩ : A⁰))
  exact IsLocalization.integralClosure (S := L) (Rf := T) (Sf := L) M

omit [IsDomain A] in
theorem normalization_localization_finite (M : Submonoid A) (hn : M ≤ A⁰) [IsLocalization M T]
    [Module.Finite A (integralClosure A L)] : Module.Finite T (integralClosure T L) := by
  let B := integralClosure A L
  let C := integralClosure T L
  haveI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI := normalization_isLocalization T L M hn
  exact Module.Finite.of_isLocalization A B M

variable {k : Type u} [Field k] [CharZero k]

theorem curve_normalization_finite (C : PrincipalOrders.Curve.{u})
    (p : C.scheme ⟶ Spec (.of k)) [LocallyOfFiniteType p] (x : C.scheme) :
    Module.Finite (C.scheme.presheaf.stalk x) (integralClosure (C.scheme.presheaf.stalk x) C.scheme.functionField) := by
  obtain ⟨U,aff,hx,_⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : C.scheme.Opens) from trivial)
  letI : Nonempty U := ⟨⟨x,hx⟩⟩
  let A := Γ(C.scheme,U)
  let T := C.scheme.presheaf.stalk x
  let L := C.scheme.functionField
  let g := (Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE (⊤ : (Spec (.of k)).Opens) U (by simp)
  letI : Algebra k A := g.hom.toAlgebra
  haveI : Algebra.FiniteType k A := RingHom.finiteType_algebraMap.mp <|
    (p.finiteType_appLE (isAffineOpen_top _) aff (by simp)).comp
      (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)
  letI := functionField_isFractionRing_of_isAffineOpen C.scheme U aff
  let e := (FractionRing.algEquiv A L).mapIntegralClosure
  haveI : Module.Finite A (integralClosure A (FractionRing A)) := normalization_finite k A
  haveI : Module.Finite A (integralClosure A L) := Module.Finite.of_surjective e.toLinearMap e.surjective
  let y : U := ⟨x,hx⟩
  letI : Algebra A T := TopCat.Presheaf.algebra_section_stalk C.scheme.presheaf y
  letI := aff.isLocalization_stalk y
  letI := functionField_isScalarTower C.scheme U y
  exact normalization_localization_finite T L (aff.primeIdealOf y).asIdeal.primeCompl
    (fun z hz => mem_nonZeroDivisors_iff_ne_zero.mpr (fun h => hz (h ▸ Ideal.zero_mem _)))

end
end ConjectureEGeometry.ChowFiniteOrder
