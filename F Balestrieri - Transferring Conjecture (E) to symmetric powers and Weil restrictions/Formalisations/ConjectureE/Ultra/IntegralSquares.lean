import ConjectureE.LocalPoints.AffineCurvePoints

/-! # The integral square of an affine model and its function field -/

open Filter Polynomial
open scoped TensorProduct nonZeroDivisors
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {F A L : Type} [Field F] [CommRing A] [Algebra F A] [Field L] [Algebra F L]

theorem square_subring [IsDomain (L ⊗[F] L)] (j : A →ₐ[F] L)
    (hj : Function.Injective j) : IsDomain (A ⊗[F] A) :=
  Function.Injective.isDomain (Algebra.TensorProduct.map j j)
    (TensorProduct.map_injective_of_flat_flat j.toLinearMap j.toLinearMap hj hj)

theorem fraction_square (F A L : Type) [Field F] [CommRing A] [IsDomain A] [Algebra F A]
    [Field L] [Algebra F L] [Algebra A L] [IsScalarTower F A L] [IsFractionRing A L]
    [IsDomain (L ⊗[F] A)] : IsDomain (L ⊗[F] L) := by
  let f := Algebra.TensorProduct.map (AlgHom.id F L) (IsScalarTower.toAlgHom F A L)
  letI : Algebra (L ⊗[F] A) (L ⊗[F] L) := f.toRingHom.toAlgebra
  haveI : IsScalarTower L (L ⊗[F] A) (L ⊗[F] L) := by
    refine IsScalarTower.of_algebraMap_eq (R := L) (S := L ⊗[F] A) (A := L ⊗[F] L) ?_
    intro a
    change a ⊗ₜ[F] (1:L) = f (a ⊗ₜ[F] (1:A))
    rw [show f = _ from rfl,Algebra.TensorProduct.map_tmul,map_one]
    rfl
  let j : A →ₐ[F] L ⊗[F] A := Algebra.TensorProduct.includeRight
  haveI : IsLocalization (A⁰.map j) (L ⊗[F] L) := by
    apply IsLocalization.tensorProduct_tensorProduct_right F L A⁰ L
    apply RingHom.ext
    intro a
    change f ((1:L) ⊗ₜ[F] a) = (1:L) ⊗ₜ[F] algebraMap A L a
    rw [show f = _ from rfl,Algebra.TensorProduct.map_tmul]
    rfl
  apply IsLocalization.isDomain_of_le_nonZeroDivisors (M := A⁰.map j)
  rintro _ ⟨a,ha,rfl⟩
  have hj : Function.Injective j := Algebra.TensorProduct.includeRight_injective
    (algebraMap F L).injective
  exact mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff j hj).mpr (nonZeroDivisors.ne_zero ha))

theorem finite_trivial [Module.Finite F A] [IsDomain (L ⊗[F] A)] (j : A →ₐ[F] L) :
    Function.Surjective (algebraMap F A) := by
  let f := Algebra.TensorProduct.lift (AlgHom.id L L) j (fun _ _ => Commute.all ..)
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    by_contra hn
    obtain ⟨r,hr,b,he⟩ :=
      (Algebra.IsIntegral.isIntegral (R := L) a).isAlgebraic.exists_nonzero_dvd
        (mem_nonZeroDivisors_of_ne_zero hn)
    have h := congrArg f he
    rw [AlgHom.commutes,map_mul,ha,zero_mul,Algebra.algebraMap_self_apply] at h
    exact hr h
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero : (1:L) ≠ 0)
  intro x
  have he : (1:L) ⊗ₜ[F] x = j x ⊗ₜ[F] (1:A) := by
    apply hi
    simp only [f,Algebra.TensorProduct.lift_tmul,map_one,one_mul,mul_one,AlgHom.id_apply]
  have h := congrArg (TensorProduct.lid F A) (congrArg (l.rTensor A) he)
  rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,hl,TensorProduct.lid_tmul,
    TensorProduct.lid_tmul,one_smul,Algebra.smul_def,mul_one] at h
  exact ⟨l (j x),h.symm⟩

end
end ConjectureE.Ultra
