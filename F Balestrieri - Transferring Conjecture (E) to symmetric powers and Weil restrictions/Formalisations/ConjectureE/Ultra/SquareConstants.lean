import ConjectureE.Ultra.IntegralSquares

/-! # Integral tensor squares and relative algebraic closure -/

open Filter Polynomial
open scoped TensorProduct nonZeroDivisors
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {F L : Type} [Field F] [Field L] [Algebra F L]

theorem scalar_of_square [IsDomain (L ⊗[F] L)] {a : L} (ha : IsIntegral F a) :
    a ∈ Set.range (algebraMap F L) := by
  let T := L ⊗[F] L
  let j : L →ₐ[F] T := Algebra.TensorProduct.includeRight
  let f := Algebra.TensorProduct.lift (AlgHom.id L L) (AlgHom.id F L)
    (fun _ _ => Commute.all ..)
  have he : (1:L) ⊗ₜ[F] a = a ⊗ₜ[F] (1:L) := by
    change j a = algebraMap L T a
    apply sub_eq_zero.mp
    by_contra hn
    have hi : IsIntegral L (j a) := (ha.map j).tower_top
    obtain ⟨r,hr,b,hb⟩ := (hi.sub isIntegral_algebraMap).isAlgebraic.exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero hn)
    have h := congrArg f hb
    have hj : f (j a) = a := by
      change f ((1:L) ⊗ₜ[F] a) = a
      rw [show f = _ from rfl,Algebra.TensorProduct.lift_tmul,map_one,one_mul]
      rfl
    rw [AlgHom.commutes,map_mul,map_sub,hj,AlgHom.commutes,Algebra.algebraMap_self_apply,
      Algebra.algebraMap_self_apply,sub_self,zero_mul] at h
    exact hr h
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero : (1:L) ≠ 0)
  have h := congrArg (TensorProduct.lid F L) (congrArg (l.rTensor L) he)
  rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,hl,TensorProduct.lid_tmul,
    TensorProduct.lid_tmul,one_smul,Algebra.smul_def,mul_one] at h
  exact ⟨l a,h.symm⟩

variable {K E : Type} [Field K] [Field E] [Algebra F K] [Algebra F E]
    [Algebra L E] [IsScalarTower F L E]

theorem constant_minpoly [IsDomain (L ⊗[F] L)] (g : K →ₐ[F] E)
    {t : K} (ht : IsIntegral F t) :
    (minpoly F t).map (algebraMap F L) ∣ minpoly L (g t) := by
  have hd : minpoly L (g t) ∣ (minpoly F t).map (algebraMap F L) := by
    apply minpoly.dvd
    rw [aeval_map_algebraMap,aeval_algHom_apply,minpoly.aeval,map_zero]
  have hq : minpoly L (g t) ∈ lifts (algebraMap F L) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    exact scalar_of_square (isIntegral_coeff_of_dvd _ _ (minpoly.monic ht)
      (minpoly.monic ((ht.map g).tower_top)) hd i)
  obtain ⟨q,hq⟩ := hq
  change q.map (algebraMap F L) = minpoly L (g t) at hq
  rw [← hq]
  apply Polynomial.map_dvd
  apply minpoly.dvd
  apply g.injective
  change g (aeval t q) = g 0
  rw [map_zero,← aeval_algHom_apply g,← aeval_map_algebraMap L,hq,minpoly.aeval]

end
end ConjectureE.Ultra
