import ConjectureEGeometry.ChowNormalizationOrders
import ConjectureEGeometry.ChowPrincipalNorm

/-! # Integral coefficients of the divisor pushed from the normalization

The factor calculation on the normalization is additive in the signed divisor.
Thus poles and zeros lying over one singular point are combined with exactly
the residue degrees occurring in the cycle pushforward. -/
open AlgebraicGeometry IsLocalRing UniqueFactorizationMonoid
namespace ConjectureEGeometry.ChowFiniteOrder
noncomputable section
universe u v
variable (A : Type u) [CommRing A] [IsLocalRing A]
variable (B : Type v) [CommRing B] [IsDomain B] [IsDedekindDomain B] [Algebra A B] [Module.Finite A B]
attribute [local instance] Classical.decEq Ideal.Quotient.field

/-- The additive contribution at the point of the local base. On closed points
of the finite cover its value is the residue-field degree. -/
def residueWeights : FreeAbelianGroup (Ideal B) →+ ℤ :=
  FreeAbelianGroup.lift fun P => ((Module.length A (B ⧸ P)).toNat : ℤ)

omit [IsLocalRing A] [Module.Finite A B] [IsDomain B] in
private theorem weight_factorCycle (I : Ideal B) :
    residueWeights A B (ChowPrincipalNorm.factorCycle B I) = ∑ P : (factors I).toFinset,
      ((factors I).count P.val : ℤ) * (Module.length A (B ⧸ P.val)).toNat := by
  classical
  rw [ChowPrincipalNorm.factorCycle, ← factors_eq_normalizedFactors]
  let weight (P : Ideal B) : ℤ := (Module.length A (B ⧸ P)).toNat
  have aux (t : Multiset (Ideal B)) : residueWeights A B ((t.map FreeAbelianGroup.of).sum) = (t.map weight).sum := by
    induction t using Multiset.induction with
    | empty => simp
    | cons P t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, map_add]
      rw [ih]
      rfl
  rw [aux, Finset.sum_multiset_map_count]
  let F (P : Ideal B) : ℤ := ((factors I).count P : ℤ) * weight P
  change _ = ∑ P : (factors I).toFinset, F P.val
  rw [Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  exact fun _ _ => nsmul_eq_mul ..

theorem weight_factorCycle_eq_length (I : Ideal B) (hi : I ≠ ⊥) (hl : Module.length A (B ⧸ I) ≠ ⊤) :
    residueWeights A B (ChowPrincipalNorm.factorCycle B I) = ((Module.length A (B ⧸ I)).toNat : ℤ) := by
  rw [weight_factorCycle, length_eq_factor_sum A B I hi]
  rw [length_eq_factor_sum A B I hi] at hl
  rw [ENat.toNat_sum (ENat.sum_ne_top.mp hl), Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro P _
  simp only [ENat.toNat_mul,ENat.toNat_coe,Nat.cast_mul]

/-- The order on any one-dimensional Noetherian local domain is the weighted
factor cycle over a finite birational Dedekind algebra. -/
theorem log_ordFrac_eq_normalization_divisor (R : Type u) [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R] (T : Type v)
    [CommRing T] [IsDomain T] [IsDedekindDomain T] [Algebra R T] [Module.Finite R T]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] [Algebra T K]
    [IsFractionRing T K] [IsScalarTower R T K] (f : Kˣ) :
    WithZero.log (Ring.ordFrac R (f : K)) = residueWeights R T
      (ChowPrincipalNorm.principal T (Units.map (FractionRing.algEquiv T K).symm.toMonoidHom f)) := by
  let e := FractionRing.algEquiv T K
  let g := Units.map e.symm.toMonoidHom f
  obtain ⟨a,b,hb₀,rep⟩ := IsFractionRing.div_surjective R f.val
  have ha : a ≠ 0 := fun h => f.ne_zero (by simpa [h] using rep.symm)
  have hb : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₀
  let m := algebraMap R T
  have map_ne (r : R) (hr : r ≠ 0) : m r ≠ 0 := by
    intro eq
    apply hr
    apply IsFractionRing.injective R K
    rw [IsScalarTower.algebraMap_apply R T K,show algebraMap R T r = 0 from eq,map_zero,map_zero]
  have compat (r : R) : e.symm (algebraMap R K r) = algebraMap T (FractionRing T) (m r) := by
    rw [IsScalarTower.algebraMap_apply R T K,e.symm.commutes]
  have rep' := congrArg e.symm rep
  rw [map_div₀,compat,compat] at rep'
  have calcOrder (r : R) (hr : r ≠ 0) : residueWeights R T (ChowPrincipalNorm.factorCycle T (Ideal.span {m r})) =
      ((Ring.ord R r).toNat : ℤ) := by
    rw [ord_eq_overring_length T K r hr]
    apply weight_factorCycle_eq_length
    · exact fun eq => map_ne r hr (Ideal.span_singleton_eq_bot.mp eq)
    · exact (ord_eq_overring_length T K r hr).symm ▸ Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hr)
  change WithZero.log (Ring.ordFrac R (f : K)) = residueWeights R T (ChowPrincipalNorm.principal T g)
  rw [ChowPrincipalNorm.principal_of_div T (m a) (m b) (map_ne a ha) (map_ne b hb) rep', map_sub,calcOrder a ha,calcOrder b hb,
    ← rep, PrincipalBaseChange.log_ordFrac_div ha hb]

end
end ConjectureEGeometry.ChowFiniteOrder
