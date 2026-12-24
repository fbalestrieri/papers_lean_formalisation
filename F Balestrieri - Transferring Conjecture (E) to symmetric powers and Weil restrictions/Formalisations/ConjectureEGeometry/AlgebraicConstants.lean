import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
import ConjectureEGeometry.ChowGroup

/-! # The constant case on a possibly singular curve

A unit of the integral closure of any one-dimensional noetherian local
domain has order zero. This applies to every nonzero rational function
algebraic over the base field, including algebraic constants that fail to
belong to an individual stalk of a nonnormal curve.
-/

open CategoryTheory AlgebraicGeometry
open ConjectureEGeometry.ZeroCycles ConjectureEGeometry.PrincipalOrders ConjectureEGeometry.Chow
namespace ConjectureEGeometry.PrincipalDegree
noncomputable section
universe u

variable {R K : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    [Field K] [Algebra R K] [IsFractionRing R K]

private theorem order_of_ring_element {a : R} (ha : a ≠ 0) :
    WithZero.log (Ring.ordFrac R (algebraMap R K a)) = ((Ring.ord R a).toNat : ℤ) := by
  have unit := mem_nonZeroDivisors_iff_ne_zero.mpr ha
  rw [Ring.ordFrac_eq_ord R ha, Ring.ordMonoidWithZeroHom_eq_coe R unit
    (ENat.coe_toNat (Ring.ord_ne_top unit)).symm]
  rfl

/-- All powers of an integral fraction admit one common denominator. The
order of the numerator is nonnegative, so the order of the fraction is too. -/
theorem order_nonneg_of_integral {z : K} (hz : z ≠ 0) (h : IsIntegral R z) :
    0 ≤ WithZero.log (Ring.ordFrac R z) := by
  obtain ⟨r, hr, denominators⟩ := h.isAlmostIntegral
  have rne : r ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hr
  have arne : algebraMap R K r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr rne
  have bound (n : ℕ) : 0 ≤ ((Ring.ord R r).toNat : ℤ) + (n : ℤ) * WithZero.log (Ring.ordFrac R z) := by
    obtain ⟨s, hs⟩ := denominators n
    rw [Algebra.smul_def] at hs
    have sne : s ≠ 0 := fun hzero => by
      rw [hzero, map_zero] at hs
      exact mul_ne_zero arne (pow_ne_zero n hz) hs.symm
    have e := congrArg (fun y : K => WithZero.log (Ring.ordFrac R y)) hs
    change WithZero.log (Ring.ordFrac R (algebraMap R K s)) =
      WithZero.log (Ring.ordFrac R (algebraMap R K r * z ^ n)) at e
    rw [map_mul, map_pow, WithZero.log_mul ((map_ne_zero (Ring.ordFrac R (K := K))).mpr arne)
      (pow_ne_zero n ((map_ne_zero (Ring.ordFrac R (K := K))).mpr hz)), WithZero.log_pow, nsmul_eq_mul,
      order_of_ring_element sne, order_of_ring_element rne] at e
    rw [← e]
    exact Int.natCast_nonneg _
  by_contra! hneg
  have ht := bound ((Ring.ord R r).toNat + 1)
  push_cast at ht
  nlinarith [show WithZero.log (Ring.ordFrac R z) ≤ -1 by omega,
    mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg (Ring.ord R r).toNat)
      (show WithZero.log (Ring.ordFrac R z) + 1 ≤ 0 by omega)]

/-- The order on the original local ring annihilates all units of its
integral closure. -/
theorem order_zero_of_integral_unit {z : K} (hz : z ≠ 0) (h : IsIntegral R z)
    (hinv : IsIntegral R z⁻¹) : WithZero.log (Ring.ordFrac R z) = 0 := by
  have a := order_nonneg_of_integral hz h
  have b := order_nonneg_of_integral (inv_ne_zero hz) hinv
  rw [map_inv₀, WithZero.log_inv] at b
  omega

variable {k : Type u} [Field k] (C : Curve.{u}) (p : C.scheme ⟶ Spec (.of k))

/-- The base-field homomorphism induced by the curve's structure morphism. -/
def baseToFunctionField : k →+* C.scheme.functionField :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ C.scheme.presheaf.germ ⊤ (genericPoint C.scheme) trivial).hom

/-- Algebraic constants, including those outside a nonnormal stalk, have
zero principal divisor on the curve. -/
theorem principalDivisor_algebraicConstant (f : C.scheme.functionFieldˣ)
    (hf : letI := (baseToFunctionField C p).toAlgebra; IsAlgebraic k f.val) :
    principalDivisor C f = 0 := by
  letI : Algebra k C.scheme.functionField := (baseToFunctionField C p).toAlgebra
  have h : IsIntegral k f.val := hf.isIntegral
  apply (FreeAbelianGroup.equivFinsupp _).injective
  ext x
  rw [principalDivisor_coeff, map_zero, Finsupp.zero_apply]
  let R := C.scheme.presheaf.stalk x.val
  let scalar : k →+* R := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫
    C.scheme.presheaf.germ ⊤ x.val trivial).hom
  letI : Algebra k R := scalar.toAlgebra
  letI : IsScalarTower k R C.scheme.functionField := .of_algebraMap_eq fun t => by
    change C.scheme.presheaf.germ ⊤ (genericPoint C.scheme) trivial (p.appTop ((Scheme.ΓSpecIso (.of k)).inv t)) = _
    exact (C.scheme.presheaf.germ_stalkSpecializes_apply (U := ⊤) trivial
      ((genericPoint_spec C.scheme).specializes trivial) _).symm
  exact order_zero_of_integral_unit f.ne_zero (h.tower_top (A := R)) (h.inv.tower_top (A := R))

end
end ConjectureEGeometry.PrincipalDegree
