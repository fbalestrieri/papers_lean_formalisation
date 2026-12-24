import ConjectureE.Ultra.SquareConstants

/-! # Integrality after a finite extension of the base field -/

open Filter Polynomial
open scoped TensorProduct nonZeroDivisors
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {F L : Type} [Field F] [Field L] [Algebra F L]

variable {K : Type} [Field K] [Algebra F K]

theorem tensor_polynomial (b : PowerBasis F K) (z : L ⊗[F] K) :
    ∃ P : L[X], aeval ((1:L) ⊗ₜ[F] b.gen) P = z := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0,map_zero _⟩
  | add z w hz hw =>
    obtain ⟨p,rfl⟩ := hz
    obtain ⟨q,rfl⟩ := hw
    exact ⟨p+q,map_add ..⟩
  | tmul x y =>
    obtain ⟨p,rfl⟩ := b.exists_eq_aeval' y
    let j : K →ₐ[F] L ⊗[F] K := Algebra.TensorProduct.includeRight
    refine ⟨C x * p.map (algebraMap F L),?_⟩
    rw [map_mul,aeval_C,aeval_map_algebraMap]
    change (x ⊗ₜ[F] (1:K)) * aeval (j b.gen) p = _
    rw [aeval_algHom_apply,show j = _ from rfl,Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

theorem finite_extension_domain (F L K : Type) [Field F] [CharZero F] [Field L] [Field K]
    [Algebra F L] [Algebra F K] [IsDomain (L ⊗[F] L)] [FiniteDimensional F K] :
    IsDomain (L ⊗[F] K) := by
  let E := AlgebraicClosure L
  let g : K →ₐ[F] E := IsAlgClosed.lift
  let f := Algebra.TensorProduct.lift (Algebra.ofId L E) g (fun _ _ => Commute.all ..)
  let b := Field.powerBasisOfFiniteOfSeparable F K
  apply Function.Injective.isDomain f
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨p,rfl⟩ := tensor_polynomial b z
  have he : aeval (g b.gen) p = 0 := by
    have H : f ((1:L) ⊗ₜ[F] b.gen) = g b.gen := by
      rw [show f = _ from rfl,Algebra.TensorProduct.lift_tmul,map_one,one_mul]
    rw [← H,aeval_algHom_apply]
    exact hz
  have hd := (constant_minpoly (L := L) g b.isIntegral_gen).trans (minpoly.dvd L (g b.gen) he)
  apply aeval_eq_zero_of_dvd_aeval_eq_zero hd
  rw [aeval_map_algebraMap]
  let j : K →ₐ[F] L ⊗[F] K := Algebra.TensorProduct.includeRight
  change aeval (j b.gen) _ = _
  rw [aeval_algHom_apply,minpoly.aeval,map_zero]

end
end ConjectureE.Ultra
