import ConjectureE.EtaleLine.EtaleDerivative
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.AdicCompletion.Completeness

/-! # Lifting sections from an affine coordinate value by a formal disc -/

open Polynomial
open scoped PowerSeries
namespace ConjectureE.EtaleLine
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {R B : Type} [CommRing R] [CommRing B]

theorem eventual_coeff_zero [Algebra ℚ R] (n : ℕ) (u : R⟦X⟧)
    (h : (PowerSeries.derivative R)^[n] u = 0) :
    ∀ j ≥ n, PowerSeries.coeff j u = 0 := by
  induction n generalizing u with
  | zero =>
    change u = 0 at h
    simp [h]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    rintro (_|j) hj
    · omega
    have e := ih _ h j (by omega)
    rw [PowerSeries.coeff_derivative] at e
    have hu : IsUnit ((j : R) + 1) := by
      have aux : IsUnit ((j : ℚ) + 1) := isUnit_iff_ne_zero.mpr (by positivity)
      simpa using aux.map (algebraMap ℚ R)
    exact hu.mul_right_cancel (e.trans (zero_mul _).symm)

theorem powerSeries_polynomial [Algebra ℚ R] (n : ℕ) (u : R⟦X⟧)
    (h : (PowerSeries.derivative R)^[n] u = 0) :
    ∃ p : R[X], (p : R⟦X⟧) = u := by
  refine ⟨PowerSeries.trunc n u, PowerSeries.ext fun j => ?_⟩
  rw [coeff_coe, PowerSeries.coeff_trunc]
  split
  · rfl
  · exact (eventual_coeff_zero n u h j (by omega)).symm

theorem polynomial_range [Algebra R B] (u : B →ₐ[R] R⟦X⟧)
    (h : ∀ b, ∃ p : R[X], (p : R⟦X⟧) = u b) :
    ∃ v : B →ₐ[R] R[X], ∀ b, (v b : R⟦X⟧) = u b := by
  choose v hv using h
  let w : B →ₐ[R] R[X] :=
    { toFun := v
      map_one' := coe_injective R (by rw [hv,map_one,coe_one])
      map_zero' := coe_injective R (by rw [hv,map_zero,coe_zero])
      map_add' := fun a b => coe_injective R (by rw [hv,map_add,coe_add,hv,hv])
      map_mul' := fun a b => coe_injective R (by rw [hv,map_mul,coe_mul,hv,hv])
      commutes' := fun a => coe_injective R (by
        rw [hv,u.commutes,Polynomial.algebraMap_eq,coe_C,PowerSeries.algebraMap_eq]) }
  exact ⟨w,hv⟩

variable [Algebra R[X] B] [Algebra R B] [IsScalarTower R R[X] B]
    [Algebra.FormallyEtale R[X] B]

/-- Start at a point of the fibre over 1. Formal smoothness extends the point
to the disc with base coordinate 1 + X. -/
theorem disc_lift (a : B →ₐ[R] R) (ha : a (coord R B) = 1) :
    ∃ u : B →ₐ[R] R⟦X⟧, u (coord R B) = PowerSeries.X + 1 ∧
      ∀ b, PowerSeries.constantCoeff (u b) = a b := by
  let I := Ideal.span {(PowerSeries.X : R⟦X⟧)}
  let t : R[X] →ₐ[R] R⟦X⟧ := aeval (PowerSeries.X + 1)
  letI := t.toRingHom.toAlgebra
  haveI : IsScalarTower R R[X] R⟦X⟧ := IsScalarTower.of_algebraMap_eq' t.comp_algebraMap.symm
  let cc : R⟦X⟧ →ₐ[R] R := { PowerSeries.constantCoeff with
    commutes' := fun r => by simp [PowerSeries.algebraMap_eq] }
  have eq : a.comp (IsScalarTower.toAlgHom R R[X] B) = cc.comp t := by
    apply Polynomial.algHom_ext
    change a (coord R B) = PowerSeries.constantCoeff (aeval _ X)
    rw [ha,aeval_X,map_add,map_one,PowerSeries.constantCoeff_X,zero_add]
  let q : B →ₐ[R[X]] R⟦X⟧ ⧸ I :=
    { ((Ideal.Quotient.mk I).comp (PowerSeries.C.comp a.toRingHom)) with
      commutes' := fun r => by
        change Ideal.Quotient.mk I (PowerSeries.C (a (algebraMap R[X] B r))) =
          Ideal.Quotient.mk I (t r)
        rw [Ideal.Quotient.eq,Ideal.mem_span_singleton,PowerSeries.X_dvd_iff,map_sub,
          PowerSeries.constantCoeff_C,sub_eq_zero]
        exact DFunLike.congr_fun eq r }
  obtain ⟨u,hu⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete q
  refine ⟨u.restrictScalars R, (u.commutes X).trans (aeval_X _), ?_⟩
  intro b
  have he : Ideal.Quotient.mk I (u b) = Ideal.Quotient.mk I (PowerSeries.C (a b)) :=
    DFunLike.congr_fun hu b
  rw [Ideal.Quotient.eq,Ideal.mem_span_singleton,PowerSeries.X_dvd_iff,map_sub,
    PowerSeries.constantCoeff_C,sub_eq_zero] at he
  exact he

theorem taylor_lift [Algebra ℚ R] (a : B →ₐ[R] R) (ha : a (coord R B) = 1)
    (h : ∀ b : B, ∃ n : ℕ, (diff R B)^[n] b = 0) :
    ∃ v : B →ₐ[R] R[X], v (coord R B) = X + 1 ∧ ∀ b, (v b).eval 0 = a b := by
  obtain ⟨u,hx,hu⟩ := disc_lift a ha
  have hp (b : B) : ∃ p : R[X], (p : R⟦X⟧) = u b := by
    have e (n : ℕ) : (PowerSeries.derivative R)^[n] (u b) = u ((diff R B)^[n] b) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, chain_rule, hx, map_add,PowerSeries.derivative_X,
          Derivation.map_one_eq_zero, add_zero, mul_one, Function.iterate_succ_apply']
    obtain ⟨n,hn⟩ := h b
    exact powerSeries_polynomial n _ (by rw [e,hn,map_zero])
  obtain ⟨v,hv⟩ := polynomial_range u hp
  refine ⟨v, coe_injective R (by rw [hv,hx,coe_add,coe_X,coe_one]), fun b => ?_⟩
  rw [← hu, ← hv, constantCoeff_coe, coeff_zero_eq_eval_zero]

/-- Every section at 1 extends to a polynomial section. -/
theorem extend_at_one [Algebra ℚ R] (a : B →ₐ[R] R) (ha : a (coord R B) = 1)
    (h : ∀ b : B, ∃ n : ℕ, (diff R B)^[n] b = 0) :
    ∃ v : B →ₐ[R[X]] R[X], ∀ b, (v b).eval 1 = a b := by
  obtain ⟨w,hw,he⟩ := taylor_lift a ha h
  let v : B →ₐ[R] R[X] := (aeval (X-1 : R[X])).comp w
  have e : v.comp (IsScalarTower.toAlgHom R R[X] B) = AlgHom.id R _ := by
    apply Polynomial.algHom_ext
    change aeval (X-1 : R[X]) (w (coord R B)) = X
    rw [hw,map_add,aeval_X,map_one,sub_add_cancel]
  let r : B →ₐ[R[X]] R[X] := { v.toRingHom with commutes' := fun p => DFunLike.congr_fun e p }
  refine ⟨r, fun b => ?_⟩
  have ee : (aeval (1 : R)).comp (aeval (X-1 : R[X])) = aeval (0 : R) := by
    apply Polynomial.algHom_ext
    simp
  change (aeval (X-1 : R[X]) (w b)).eval 1 = a b
  rw [← he]
  simpa only [AlgHom.comp_apply, coe_aeval_eq_eval] using DFunLike.congr_fun ee (w b)

end
end ConjectureE.EtaleLine
