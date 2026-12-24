import ConjectureEGeometry.PrincipalBaseChangeBranches

/-! # Orders of fractions as differences of lengths

In a Noetherian domain of dimension at most one, the order of a nonzero
fraction is the difference of the lengths of the quotients by its numerator
and denominator.
-/
open AlgebraicGeometry CategoryTheory IsLocalRing
namespace ConjectureEGeometry.PrincipalBaseChange
open PrincipalOrders ZeroCycles ZeroCycles.Localization
noncomputable section
universe u

/-- Integer-valued length difference for a chosen numerator and denominator. -/
abbrev ordDifference (R : Type*) [CommRing R] (a b : R) : ℤ :=
  ((Ring.ord R a).toNat : ℤ) - (Ring.ord R b).toNat

/-- The order on a fraction field agrees with the length difference for every presentation. -/
theorem log_ordFrac_div {R L : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Ring.KrullDimLE 1 R] [Field L] [Algebra R L] [IsFractionRing R L]
    {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    WithZero.log (Ring.ordFrac R (algebraMap R L a / algebraMap R L b)) = ordDifference R a b := by
  have rule (z : R) (hz : z ≠ 0) : Ring.ordFrac R (algebraMap R L z) =
      (Multiplicative.ofAdd ((Ring.ord R z).toNat : ℤ) : Multiplicative ℤ) := by
    have reg := mem_nonZeroDivisors_iff_ne_zero.mpr hz
    rw [Ring.ordFrac_eq_ord R hz, Ring.ordMonoidWithZeroHom_eq_coe R reg (ENat.coe_toNat (Ring.ord_ne_top reg)).symm]
  rw [map_div₀, WithZero.log_div, rule _ ha, rule _ hb]
  · rfl
  · rw [rule _ ha]; exact WithZero.coe_ne_zero
  · rw [rule _ hb]; exact WithZero.coe_ne_zero

end
end ConjectureEGeometry.PrincipalBaseChange
