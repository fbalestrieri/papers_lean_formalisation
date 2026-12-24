import ConjectureE.Core.IntegralFamily
import ConjectureEGeometry.ChowAffineLineDegree

/-!
# The two-point divisor on the line and its pullback

Over a field, [t] − [u] is the principal divisor of (T−t)/(T−u) on
the affine line. Pulling it to a finite flat scheme gives the sum of
the corresponding differences on the integral components, weighted by
the lengths at their generic points.
-/

open AlgebraicGeometry CategoryTheory
open ConjectureEGeometry ConjectureEGeometry.FlatCurvePullback
open ConjectureEGeometry.PrincipalOrders ConjectureEGeometry.PrincipalBaseChange
open ConjectureEGeometry.Chow ConjectureEGeometry.ChowPrincipalNorm
open scoped Polynomial
noncomputable section

namespace ConjectureE.Family
universe u

variable {K : Type u} [Field K]
attribute [local instance] at_closed

abbrev lineCurve (K : Type u) [Field K] : Curve where
  scheme := line K
  dimension := (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim K[X]).trans
    (PrincipalDegree.polynomialDimension K)

theorem realize_linear_factor (t : K) :
    realize K[X] (factorCycle K[X] (Ideal.span {Polynomial.X - Polynomial.C t})) =
      atCycle t := by
  classical
  have hp := Polynomial.prime_X_sub_C t
  have hi := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  rw [factorCycle_of_prime _ _ (Ideal.prime_of_isPrime
    (mt Ideal.span_singleton_eq_bot.mp hp.ne_zero) hi)]
  let x := ZeroCycles.imagePoint (atMap t) (ZeroCycle.specPoint K)
  have hx : (x.val : PrimeSpectrum K[X]).asIdeal = Ideal.span {Polynomial.X - Polynomial.C t} := by
    change Ideal.comap (Polynomial.evalRingHom t)
      ((ZeroCycle.specPoint K).val : PrimeSpectrum K).asIdeal = _
    rw [Subsingleton.elim ((ZeroCycle.specPoint K).val : PrimeSpectrum K) (⊥ : PrimeSpectrum K),
      PrimeSpectrum.asIdeal_bot, ← RingHom.ker_eq_comap_bot, Polynomial.ker_evalRingHom]
  change _ = ZeroCycles.pushforward (atMap t) (ZeroCycles.point _)
  rw [ZeroCycles.pushforward_point, ZeroCycles.Localization.multiplicity_closedImmersion,
    one_smul]
  apply (FreeAbelianGroup.equivFinsupp _).injective
  apply Finsupp.ext
  intro y
  change FreeAbelianGroup.coeff y (realize _ _) = FreeAbelianGroup.coeff y (FreeAbelianGroup.of x)
  rw [coeff_realize]
  change FreeAbelianGroup.toFinsupp (FreeAbelianGroup.of _) _ =
    FreeAbelianGroup.toFinsupp (FreeAbelianGroup.of x) y
  rw [FreeAbelianGroup.toFinsupp_of, FreeAbelianGroup.toFinsupp_of, ← hx,
    Finsupp.single_apply, Finsupp.single_apply]
  by_cases h : x = y
  · subst y
    simp
  · rw [if_neg h, if_neg (fun e => h (Subtype.ext (PrimeSpectrum.ext e)))]

scoped instance lineAlgebra (K : Type u) [Field K] :
    Algebra K[X] (line K).functionField :=
  AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec (.of K[X])

/-- The parameter pair is arbitrary, so the formula is reusable on any affine chart. -/
theorem exists_line_function_value (t u : K) :
    ∃ r : (lineCurve K).scheme.functionFieldˣ,
      r.val = algebraMap K[X] (line K).functionField (Polynomial.X - Polynomial.C t) /
        algebraMap K[X] (line K).functionField (Polynomial.X - Polynomial.C u) ∧
      principalDivisor (lineCurve K) r = atCycle t - atCycle u := by
  let a := Polynomial.X - Polynomial.C t
  let b := Polynomial.X - Polynomial.C u
  have ha : a ≠ 0 := Polynomial.X_sub_C_ne_zero t
  have hb : b ≠ 0 := Polynomial.X_sub_C_ne_zero u
  let φ := algebraMap K[X] (FractionRing K[X])
  have inj := IsFractionRing.injective K[X] (FractionRing K[X])
  let r := Units.mk0 (φ a / φ b) (div_ne_zero (by simpa only [map_zero] using inj.ne ha)
    (by simpa only [map_zero] using inj.ne hb))
  refine ⟨Units.map (specField K[X]).toMonoidHom r, ?_, ?_⟩
  · change specField K[X] (φ a / φ b) = _
    rw [map_div₀, show φ = algebraMap K[X] (FractionRing K[X]) from rfl,
      (specField K[X]).commutes, (specField K[X]).commutes]
  refine (realize_principal_eq_divisor K[X] (PrincipalDegree.polynomialDimension K) r).symm.trans ?_
  rw [principal_of_div K[X] a b ha hb rfl,
    map_sub, realize_linear_factor, realize_linear_factor]

theorem exists_line_function (t u : K) :
    ∃ r : (lineCurve K).scheme.functionFieldˣ,
      principalDivisor (lineCurve K) r = atCycle t - atCycle u := by
  obtain ⟨r,_,h⟩ := exists_line_function_value t u
  exact ⟨r,h⟩

section Curves
variable {C D : Curve.{u}} (f : D.scheme ⟶ C.scheme) [Flat f] [IsDominant f]

theorem order_pull (y : D.scheme) (q : C.scheme.functionFieldˣ) :
    order D y (Units.map (functionFieldPullback (D := D) (C := C) f) q) =
      order C (f y) q * fibreLength f y := by
  let R := C.scheme.presheaf.stalk (f y)
  let S := D.scheme.presheaf.stalk y
  letI : Algebra R S := (f.stalkMap y).hom.toAlgebra
  haveI : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom (f.stalkMap y).hom)
  haveI : Module.Flat R S := Flat.stalkMap f y
  obtain ⟨a, b, hb, eq⟩ := IsFractionRing.div_surjective R q.val
  have ha : a ≠ 0 := fun h => q.ne_zero (by simpa [h] using eq.symm)
  have hb' : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  rw [component_order_of_fraction (C := C) (D := D) f y q a b ha hb' eq]
  change ordDifference S (algebraMap R S a) (algebraMap R S b) =
    WithZero.log (Ring.ordFrac R q.val) * _
  rw [← eq, log_ordFrac_div ha hb', ordDifference, ordDifference, sub_mul,
    ord_flat, ord_flat, ENat.toNat_mul, ENat.toNat_mul, Nat.cast_mul, Nat.cast_mul]
  rfl

theorem divisor_pull [IsFinite f] (q : C.scheme.functionFieldˣ) :
    principalDivisor D (Units.map (functionFieldPullback (D := D) (C := C) f) q) =
      pullCycles f (principalDivisor C q) := by
  apply (FreeAbelianGroup.equivFinsupp _).injective
  apply Finsupp.ext
  intro y
  rw [principalDivisor_coeff, order_pull]
  change _ = FreeAbelianGroup.coeff y (pullCycles _ _)
  rw [coeff_pullCycles]
  exact congrArg (· * (fibreLength f y.val : ℤ))
    (principalDivisor_coeff C q (ZeroCycles.imagePoint f y)).symm

end Curves

end ConjectureE.Family
