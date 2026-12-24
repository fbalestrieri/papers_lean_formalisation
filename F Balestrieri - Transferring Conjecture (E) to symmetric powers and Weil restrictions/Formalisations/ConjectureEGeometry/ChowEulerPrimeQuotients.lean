import ConjectureEGeometry.ChowParameterEuler

/-! # Scalar Euler characteristics of prime cyclic modules

The cyclic factors at minimal primes contribute the order of the scalar
on the corresponding reduced component. Factors at nonminimal primes have
zero Euler characteristic on a ring of dimension at most one.
-/
open LinearMap
namespace ConjectureEGeometry.PrincipalBaseChange
noncomputable section
universe u v w

variable {R : Type u} [CommRing R]

theorem parameterEuler_equiv (t : R) {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    parameterEuler R t M = parameterEuler R t N := by
  have ran : (range (times t M)).map e.toLinearMap = range (times t N) := by
    ext x
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨e a,(e.map_smul t a).symm⟩
    · rintro ⟨a,rfl⟩
      refine ⟨t • e.symm a,⟨_,rfl⟩,?_⟩
      simp
  have kr : (ker (times t M)).map e.toLinearMap = ker (times t N) := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      change t • e a = 0
      rw [← e.map_smul, show t • a = 0 from ha, map_zero]
    · intro ha
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      change t • e.symm x = 0
      rw [← e.symm.map_smul, show t • x = 0 from ha, map_zero]
  let q := Submodule.Quotient.equiv _ _ e ran
  let k := (e.submoduleMap (ker (times t M))).trans (LinearEquiv.ofEq _ _ kr)
  unfold parameterEuler
  rw [q.length_eq, k.length_eq]

private theorem quotientRangeLength (t : R) (I : Ideal R) :
    Module.length R ((R ⧸ I) ⧸ range (times t (R ⧸ I))) = Ring.ord (R ⧸ I) (Ideal.Quotient.mk I t) := by
  let S := R ⧸ I
  let a := Ideal.Quotient.mk I t
  have eqRange : range (times t S) = (range (times a S)).restrictScalars R := by
    ext x
    exact Iff.rfl
  change Module.length R (S ⧸ range (times t S)) = Ring.ord S a
  rw [eqRange, (Submodule.Quotient.restrictScalarsEquiv R (range (times a S))).length_eq,
    Module.length_eq_of_surjective (R := S) (Ideal.Quotient.mk_surjective (I := I))]
  have h : range (times a S) = Ideal.span {a} := by
    ext x
    rw [Ideal.mem_span_singleton]
    exact ⟨fun ⟨c,hc⟩ => ⟨c,hc.symm⟩, fun ⟨c,hc⟩ => ⟨c,hc.symm⟩⟩
  rw [h, Ring.ord]

private theorem parameterEuler_quotient_ne (t : R) (q : PrimeSpectrum R) (ht : t ∉ q.asIdeal) :
    parameterEuler R t (R ⧸ q.asIdeal) = ((Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal t)).toNat : ℤ) := by
  let a := Ideal.Quotient.mk q.asIdeal t
  have ha : a ≠ 0 := fun h => ht (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hk : ker (times t (R ⧸ q.asIdeal)) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    exact (mul_eq_zero.mp (show a * x = 0 from hx)).resolve_left ha
  unfold parameterEuler
  rw [quotientRangeLength, hk, Module.length_bot]; simp

/-- At a minimal prime a regular scalar acts injectively on the prime quotient. -/
theorem parameterEuler_quotient_minimal (t : R) (ht : t ∈ nonZeroDivisors R) (q : PrimeSpectrum R)
    (hq : q.asIdeal ∈ minimalPrimes R) :
    parameterEuler R t (R ⧸ q.asIdeal) = ((Ring.ord (R ⧸ q.asIdeal) (Ideal.Quotient.mk q.asIdeal t)).toNat : ℤ) :=
  parameterEuler_quotient_ne t q (fun h => notMem_nonZeroDivisors_of_mem_mem_minimalPrimes h hq ht)

/-- A cyclic factor at a nonminimal prime has zero scalar Euler characteristic. -/
theorem parameterEuler_quotient_nonminimal [Ring.KrullDimLE 1 R] (t : R) (q : PrimeSpectrum R)
    (hq : q.asIdeal ∉ minimalPrimes R) : parameterEuler R t (R ⧸ q.asIdeal) = 0 := by
  letI : q.asIdeal.IsMaximal := (Ring.krullDimLE_one_iff.mp inferInstance q.asIdeal q.isPrime).resolve_left hq
  letI : Field (R ⧸ q.asIdeal) := Ideal.Quotient.field q.asIdeal
  by_cases ht : t ∈ q.asIdeal
  · have eq : times t (R ⧸ q.asIdeal) = 0 := by
      apply LinearMap.ext
      intro x
      change (Ideal.Quotient.mk q.asIdeal t) * x = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ht, zero_mul]
    unfold parameterEuler
    rw [eq, LinearMap.range_zero, LinearMap.ker_zero, Module.length_top,
      (Submodule.quotEquivOfEqBot _ rfl).length_eq, sub_self]
  · have ha : Ideal.Quotient.mk q.asIdeal t ≠ 0 := fun h => ht (Ideal.Quotient.eq_zero_iff_mem.mp h)
    rw [parameterEuler_quotient_ne t q ht, Ring.ord_of_isUnit (isUnit_iff_ne_zero.mpr ha)]
    simp

end
end ConjectureEGeometry.PrincipalBaseChange
