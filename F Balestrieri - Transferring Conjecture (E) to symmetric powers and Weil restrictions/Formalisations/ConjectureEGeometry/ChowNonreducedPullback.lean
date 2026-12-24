import ConjectureEGeometry.ChowNonreducedOrders
import ConjectureEGeometry.ChowComponentMultiplicity
import ConjectureEGeometry.ChowRamifiedPullback
import ConjectureEGeometry.ChowGroup
import Mathlib.RingTheory.Flat.TorsionFree

/-! # Pullback of a principal curve relation with all multiplicities

For a finite flat map to an integral curve the closed-point coefficients
are the lengths of its local fibres. The component coefficients are the
lengths at the generic points of its source, including nilpotents.
-/
open AlgebraicGeometry CategoryTheory
namespace ConjectureEGeometry.FlatCurvePullback
open GenericMultiplicity PrincipalBaseChange PrincipalOrders Chow ZeroCycles
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] componentDominant

private theorem weighted_component_orders {Z : Scheme.{u}} (y : Z) [Fintype (ComponentsAt Z y)]
    [IsNoetherianRing (Z.presheaf.stalk y)] [Ring.KrullDimLE 1 (Z.presheaf.stalk y)]
    (a : Z.presheaf.stalk y) (ha : a ∈ nonZeroDivisors _) :
    Ring.ord _ a = ∑ T : ComponentsAt Z y, componentLength T.val *
      Ring.ord _ (componentRestriction T a) := by
  classical
  let R := Z.presheaf.stalk y
  letI := (minimalPrimes.finite_of_isNoetherianRing R).fintype
  let e := componentAtPrimeEquiv Z y
  let H (p : minimalPrimes R) := localLength p R * Ring.ord (R ⧸ p.val) (Ideal.Quotient.mk p.val a)
  calc
    _ = ∑ p : minimalPrimes R, H p := by
      simpa only [H,localLength_self] using ord_eq_sum_minimalPrime_lengths a ha
    _ = ∑ T : ComponentsAt Z y, H (e T) := (e.sum_comp H).symm
    _ = _ := Finset.sum_congr rfl fun T _ => congrArg₂ (· * ·) (localLength_eq_componentLength y T) (ord_component T a)

variable {C : Curve.{u}} {Z : Scheme.{u}} (f : Z ⟶ C.scheme) [IsFinite f] [Flat f]

/-- At each point, multiplication by the local fibre length on the base curve
equals the sum of orders on the components, weighted by their generic lengths. -/
theorem order_mul_fibreLength_allComponents (y : Z) [Fintype (ComponentsAt Z y)] (q : C.scheme.functionFieldˣ) :
    order C (f y) q * fibreLength f y = ∑ T : ComponentsAt Z y,
      ((componentLength T.val).toNat : ℤ) * order (coverCurve f T.val) (componentPoint T) (coverFunction f T.val q) := by
  classical
  let R := C.scheme.presheaf.stalk (f y)
  let S := Z.presheaf.stalk y
  let φ := f.stalkMap y
  letI : Algebra R S := φ.hom.toAlgebra
  letI : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom φ.hom)
  letI : Module.Flat R S := Flat.stalkMap f y
  letI := EtaleCurvePullback.sourceNoetherian f
  letI : Ring.KrullDimLE 1 (Z.presheaf.stalk y) := by
    apply Ring.krullDimLE_iff.mpr
    rw [ringKrullDim_stalk_eq_coheight]
    have h := (dimension_le_of_quasiFinite f).trans C.dimension.le
    exact (Order.coheight_le_krullDim y).trans
      ((Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Z))).symm.le.trans h)
  obtain ⟨a,b,hb,eq⟩ := IsFractionRing.div_surjective R q.val
  have ha : a ≠ 0 := by intro e; exact q.ne_zero (by simpa [e] using eq.symm)
  have hb' : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have eqSum (z : R) (hz : z ≠ 0) : ((Ring.ord R z).toNat : ℤ) * fibreLength f y =
      ∑ T : ComponentsAt Z y, ((componentLength T.val).toNat : ℤ) * ((Ring.ord _ (componentRestriction T (φ z))).toNat : ℤ) := by
    have reg : φ z ∈ nonZeroDivisors S := by
      apply mem_nonZeroDivisors_iff_right.mpr
      intro x hx
      apply Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S) (mem_nonZeroDivisors_iff_ne_zero.mpr hz)
      change φ z * x = φ z * 0
      simpa [mul_comm] using hx
    have h := weighted_component_orders y (φ z) reg
    have finite := Ring.ord_ne_top reg
    rw [h] at finite
    calc _ = ((Ring.ord S (φ z)).toNat : ℤ) := by
           change _ = ((Ring.ord S (algebraMap R S z)).toNat : ℤ)
           rw [ord_flat, ENat.toNat_mul, Nat.cast_mul]; rfl
         _ = _ := by rw [h, ENat.toNat_sum (ENat.sum_ne_top.mp finite), Nat.cast_sum]; simp only [ENat.toNat_mul,Nat.cast_mul]
  change WithZero.log (Ring.ordFrac R q.val) * _ = _
  rw [← eq, log_ordFrac_div ha hb', ordDifference, sub_mul, eqSum a ha, eqSum b hb', ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro T _
  rw [coverFunction, component_order_of_fraction (C := C) (D := coverCurve f T.val)
    (componentMap f T.val) (componentPoint T) q a b ha hb' eq, ordDifference, mul_sub]
  have h (z : R) : (componentMap f T.val).stalkMap (componentPoint T) z = componentRestriction T (φ z) := by
    unfold componentMap
    rw [Scheme.Hom.stalkMap_comp]; rfl
  rw [h, h]

/-- The equality on integral cycles retains ramification and generic multiplicity. -/
theorem pull_principalDivisor_weighted (q : C.scheme.functionFieldˣ) :
    letI := EtaleCurvePullback.componentsFinite f
    pullCycles f (principalDivisor C q) =
      ∑ T : irreducibleComponents Z, (componentLength T).toNat • pushforward (componentι T)
        (principalDivisor (coverCurve f T) (coverFunction f T q)) := by
  classical
  letI := EtaleCurvePullback.componentsFinite f
  apply (FreeAbelianGroup.equivFinsupp _).injective
  apply Finsupp.ext
  intro y
  change FreeAbelianGroup.coeff y (pullCycles f _) = FreeAbelianGroup.coeff y _
  have hc : FreeAbelianGroup.coeff (imagePoint f y) (principalDivisor C q) = order C (f y.val) q :=
    principalDivisor_coeff C q (imagePoint f y)
  rw [coeff_pullCycles, map_sum, hc]
  simp_rw [map_nsmul, coeff_pushforward_component, nsmul_eq_mul]
  let P (T : irreducibleComponents Z) := y.val ∈ T.val
  let H (T : irreducibleComponents Z) (h : P T) := ((componentLength T).toNat : ℤ) *
    FreeAbelianGroup.coeff (closedComponentPoint T y h) (principalDivisor (coverCurve f T) (coverFunction f T q))
  refine (order_mul_fibreLength_allComponents f y.val q).trans
    ((Finset.sum_congr rfl ?_).trans ((sum_dite_subtype P H).symm.trans (Finset.sum_congr rfl ?_)))
  · intro T _
    exact congrArg (((componentLength T.val).toNat : ℤ) * ·) (principalDivisor_coeff (coverCurve f T.val) (coverFunction f T.val q)
      (closedComponentPoint T.val y T.property)).symm
  · intro T _
    by_cases hy : y.val ∈ T.val
    · rw [dif_pos (show P T from hy), dif_pos hy]
    · rw [dif_neg (show ¬ P T from hy), dif_neg hy, mul_zero]

/-- Length-weighted finite flat pullback kills the principal relation on a curve;
the total pullback scheme may have nilpotents. -/
theorem class_pull_principalDivisor_weighted (q : C.scheme.functionFieldˣ) :
    classOf Z (pullCycles f (principalDivisor C q)) = 0 := by
  classical
  letI := EtaleCurvePullback.componentsFinite f
  rw [pull_principalDivisor_weighted, map_sum]
  apply Finset.sum_eq_zero
  intro T _
  rw [map_nsmul, principal_class_zero ⟨coverCurve f T, componentι T⟩ (coverFunction f T q), nsmul_zero]

end
end ConjectureEGeometry.FlatCurvePullback
