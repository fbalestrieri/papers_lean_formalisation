import ConjectureEGeometry.ChowNormCokernel

/-! # The local norm formula over a singular base

For a finite extension A ⊆ B of one-dimensional domains, with A local,
normalized models T and U, the order over A of the field norm of b equals
the A-length of B/bB. Neither A nor B is required to be normal, and B can
have several closed points. -/
open AlgebraicGeometry
namespace ConjectureEGeometry.ChowFiniteOrder
noncomputable section
universe u v w z
variable (A : Type u) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
variable (T : Type v) [CommRing T] [IsDomain T] [IsDedekindDomain T] [Algebra A T] [Module.Finite A T]
variable (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] [Algebra T K] [IsFractionRing T K] [IsScalarTower A T K]

/-- Even an integral element of the normalized overring which is not an
element of A has a well-defined order over A, calculated from its normalized
prime cycle. -/
theorem log_ordFrac_of_normalized_element (t : T) (ht : t ≠ 0) :
    WithZero.log (Ring.ordFrac A (algebraMap T K t)) =
      residueWeights A T (ChowPrincipalNorm.factorCycle T (Ideal.span {t})) := by
  let e := FractionRing.algEquiv T K
  let f := Units.mk0 (algebraMap T K t) (by simpa only [map_zero] using (IsFractionRing.injective T K).ne ht)
  have rep : algebraMap T (FractionRing T) t / algebraMap T (FractionRing T) 1 =
      (Units.map e.symm.toMonoidHom f : (FractionRing T)ˣ).val := by
    change _ = e.symm (algebraMap T K t)
    rw [e.symm.commutes,map_one,div_one]
  change WithZero.log (Ring.ordFrac A (f : K)) = _
  rw [log_ordFrac_eq_normalization_divisor A T K f,ChowPrincipalNorm.principal_of_div T t 1 ht one_ne_zero rep]
  have topUnit : IsUnit (⊤ : Ideal T) := Ideal.isUnit_iff.mpr rfl
  simp [ChowPrincipalNorm.factorCycle, UniqueFactorizationMonoid.normalizedFactors_of_isUnit topUnit]

variable (B : Type w) [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B]
variable (U : Type z) [CommRing U] [IsDomain U] [IsDedekindDomain U]
  [Algebra B U] [Module.Finite B U] [Algebra T U] [Module.Finite T U] [Module.IsTorsionFree T U]
  [Algebra A U] [IsScalarTower A T U] [IsScalarTower A B U] [PerfectField (FractionRing T)]
variable (L : Type*) [Field L] [Algebra B L] [IsFractionRing B L] [Algebra U L] [IsFractionRing U L] [IsScalarTower B U L]
variable [Algebra T L] [Algebra K L] [IsScalarTower T K L] [IsScalarTower T U L] [FiniteDimensional K L]

include T U in
/-- The order of the field norm is the full length over the singular base,
including every branch and every residue degree in the finite algebra. -/
theorem log_ordFrac_norm_eq_cokernel_length (b : B) (hb : b ≠ 0) :
    WithZero.log (Ring.ordFrac A (Algebra.norm K (algebraMap B L b))) = ((Module.length A (B ⧸ Ideal.span {b})).toNat : ℤ) := by
  let t := algebraMap B U b
  have nz : t ≠ 0 := by
    intro zero
    apply hb
    apply IsFractionRing.injective B L
    rw [IsScalarTower.algebraMap_apply B U L, show algebraMap B U b = 0 from zero,map_zero,map_zero]
  have lengthEq := length_finite_birational_section A B U L b hb
  haveI : IsIntegralClosure U T L := IsIntegralClosure.of_isIntegrallyClosed _ _ _
  rw [IsScalarTower.algebraMap_apply B U L, ← Algebra.algebraMap_intNorm (A := T) (B := U) (K := K) (L := L), log_ordFrac_of_normalized_element A T K _
    (Algebra.intNorm_eq_zero.not.mpr nz), ← ChowPrincipalNorm.push_integral_principal T U,
    ← weight_factor_comp A T U, lengthEq]
  letI : Module.Finite A U := Module.Finite.trans B U
  apply weight_factorCycle_eq_length A U
  · exact fun h => nz (Ideal.span_singleton_eq_bot.mp h)
  · rw [← lengthEq]
    exact Module.length_ne_top_iff.mpr (finiteLength_section A B b hb)

end
end ConjectureEGeometry.ChowFiniteOrder
