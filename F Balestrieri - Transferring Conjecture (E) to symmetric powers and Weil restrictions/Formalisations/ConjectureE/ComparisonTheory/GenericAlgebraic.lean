import ConjectureE.GeometricCohomology.SpreadEtale

/-! # Algebraic elements in the generic fibre and finiteness on a principal open -/

namespace ConjectureE.ComparisonTheory.Curves
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

open Polynomial
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

open scoped nonZeroDivisors TensorProduct
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable [IsDomain R] [Algebra R A]

theorem descends [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [IsLocalization (Algebra.algebraMapSubmonoid A R⁰) B]
    (x : A) (hx : IsAlgebraic R (algebraMap A B x)) : IsAlgebraic R x := by
  obtain ⟨p,hp,he⟩ := hx
  have H : algebraMap A B (aeval x p) = 0 := by
    change IsScalarTower.toAlgHom R A B (aeval x p) = 0
    rw [← aeval_algHom_apply]
    exact he
  obtain ⟨⟨_,r,hr,rfl⟩,h⟩ := (IsLocalization.map_eq_zero_iff
    (Algebra.algebraMapSubmonoid A R⁰) B _).mp H
  exact ⟨Polynomial.C r * p,mul_ne_zero (Polynomial.C_ne_zero.mpr
    (nonZeroDivisors.ne_zero hr)) hp,by rw [map_mul,aeval_C];exact h⟩

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem over_generic (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    [Module.Finite K (K ⊗[R] A)] : Algebra.IsAlgebraic R A := by
  let B := K ⊗[R] A
  refine ⟨fun x => descends (B := B) x ?_⟩
  exact (IsFractionRing.isAlgebraic_iff R K B).mpr (IsAlgebraic.of_finite K _)

theorem algebraic_of_etale [Algebra.Etale R A] : Algebra.IsAlgebraic R A := by
  let K := FractionRing R
  haveI : Module.Finite K (K ⊗[R] A) := Module.Finite.of_quasiFinite
  exact over_generic K

end
end ConjectureE.ComparisonTheory.Curves
