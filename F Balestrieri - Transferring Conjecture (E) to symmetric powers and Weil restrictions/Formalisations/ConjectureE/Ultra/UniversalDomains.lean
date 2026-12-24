import ConjectureE.Ultra.SquareFiniteExtension
import ConjectureE.Ultra.TensorSpecialization

/-! # A geometric integrality criterion via the tensor square -/

open Filter Polynomial
open scoped TensorProduct nonZeroDivisors
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {F A L : Type} [Field F] [CommRing A] [Algebra F A] [Field L] [Algebra F L]

def UniversalDomain (F A : Type) [Field F] [CommRing A] [Algebra F A] :=
  ∀ (K : Type) [Field K] [Algebra F K], IsDomain (K ⊗[F] A)

theorem universal_of_square (F L : Type) [Field F] [CharZero F] [Field L] [Algebra F L]
    [IsDomain (L ⊗[F] L)] : UniversalDomain F L := by
  intro K _ _
  haveI := domain_of_finite_domains F L K fun E _ _ _ => finite_extension_domain F L E
  exact MulEquiv.isDomain _ (Algebra.TensorProduct.comm F K L).toMulEquiv

theorem UniversalDomain.of_injective (h : UniversalDomain F L)
    (j : A →ₐ[F] L) (hj : Function.Injective j) : UniversalDomain F A := by
  intro K _ _
  haveI := h K
  exact Function.Injective.isDomain (Algebra.TensorProduct.map (AlgHom.id F K) j)
    (TensorProduct.map_injective_of_flat_flat (LinearMap.id : K →ₗ[F] K)
      j.toLinearMap Function.injective_id hj)

theorem UniversalDomain.baseChange (h : UniversalDomain F A) (K : Type) [Field K] [Algebra F K] :
    UniversalDomain K (K ⊗[F] A) := by
  intro E _ _
  letI : Algebra F E := Algebra.compHom E (algebraMap F K)
  haveI : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI := h E
  exact MulEquiv.isDomain _ (Algebra.TensorProduct.cancelBaseChange F K K E A).toMulEquiv

theorem UniversalDomain.fractions (h : UniversalDomain F A) [CharZero F] [IsDomain A]
    (E : Type) [Field E] [Algebra F E] [Algebra A E] [IsScalarTower F A E] [IsFractionRing A E] :
    UniversalDomain F E := by
  haveI := h E
  haveI := fraction_square F A E
  exact universal_of_square F E

end
end ConjectureE.Ultra
