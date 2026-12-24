import ConjectureE.Tsen.ConstantExtension

/-! # The rational function field with algebraically closed constants -/

open IntermediateField Polynomial
open scoped Polynomial nonZeroDivisors
namespace ConjectureE.Tsen
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable (k F Ω : Type) [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra k[X] F]
    [IsScalarTower k k[X] F] [IsFractionRing k[X] F] [Algebra F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω]

abbrev param : Ω := algebraMap F Ω (algebraMap k[X] F X)

omit [IsFractionRing k[X] F] in
theorem param_eval (p : k[X]) :
    aeval (param k F Ω) p = algebraMap F Ω (algebraMap k[X] F p) := by
  rw [param,aeval_algebraMap_apply,aeval_algebraMap_apply,aeval_X_left_apply]

theorem param_transcendental : Transcendental k (param k F Ω) := by
  apply transcendental_iff_injective.mpr
  intro p q e
  rw [param_eval,param_eval] at e
  exact IsFractionRing.injective k[X] F ((algebraMap F Ω).injective e)

variable (D : Type) [Field D] [Algebra k D] [Algebra.IsAlgebraic k D] [Algebra D Ω]
    [IsScalarTower k D Ω]

theorem param_inj : Function.Injective (aeval (param k F Ω) : D[X] →ₐ[D] Ω) :=
  transcendental_iff_injective.mp ((param_transcendental k F Ω).extendScalars D)

abbrev rationalConstants := adjoin F (Set.range (algebraMap D Ω))

omit [IsFractionRing k[X] F] [Algebra.IsAlgebraic k D] [IsScalarTower k D Ω] [IsScalarTower k F Ω] [IsScalarTower k k[X] F] [Algebra k F] [Algebra k Ω] [Algebra k D] in
theorem param_mem (p : D[X]) : aeval (param k F Ω) p ∈ rationalConstants F Ω D := by
  have hc (d : D) : algebraMap D Ω d ∈ rationalConstants F Ω D :=
    subset_adjoin F _ ⟨d,rfl⟩
  have ht : param k F Ω ∈ rationalConstants F Ω D := IntermediateField.algebraMap_mem _ _
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n d =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X]
    exact mul_mem (hc d) (pow_mem ht n)

theorem ratio (x : rationalConstants F Ω D) : ∃ p q : D[X],
    x.val = aeval (param k F Ω) p / aeval (param k F Ω) q := by
  let j := (aeval (param k F Ω) : D[X] →ₐ[D] Ω)
  let f : FractionRing D[X] →+* Ω := IsFractionRing.lift (g := j.toRingHom) (param_inj k F Ω D)
  have he (p : D[X]) : f (algebraMap D[X] (FractionRing D[X]) p) = j p :=
    IsFractionRing.lift_algebraMap (g := j.toRingHom) _ _
  have mem (p : D[X]) : j p ∈ f.fieldRange := ⟨_,he p⟩
  have hF (p : k[X]) : algebraMap F Ω (algebraMap k[X] F p) ∈ f.fieldRange := by
    rw [← param_eval,← aeval_map_algebraMap D]
    exact mem _
  have sub : (rationalConstants F Ω D).toSubfield ≤ f.fieldRange := by
    rw [rationalConstants,adjoin_toSubfield,Subfield.closure_le]
    rintro _ (⟨y,rfl⟩ | ⟨y,rfl⟩)
    · obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective k[X] y
      rw [map_div₀]
      exact div_mem (hF p) (hF q)
    · rw [← aeval_C (param k F Ω)]
      exact mem _
  obtain ⟨y,hy⟩ := RingHom.mem_fieldRange.mp (sub x.property)
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective D[X] y
  rw [map_div₀,he,he] at hy
  exact ⟨p,q,hy.symm⟩

include k in
theorem constants_cOne [IsAlgClosed D] : COne (rationalConstants F Ω D) := by
  let E := rationalConstants F Ω D
  let f : D[X] →+* E :=
    (aeval (param k F Ω) : D[X] →ₐ[D] Ω).toRingHom.codRestrict E (param_mem k F Ω D)
  letI : Algebra D[X] E := f.toAlgebra
  haveI : FaithfulSMul D[X] E := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (fun p q e => param_inj k F Ω D (congrArg Subtype.val e))
  haveI : IsFractionRing D[X] E := by
    apply IsFractionRing.of_field
    intro x
    obtain ⟨p,q,h⟩ := ratio k F Ω D x
    exact ⟨p,q,Subtype.ext h⟩
  intro I _ P h d
  exact rational D P h d

theorem rational_solution [CharZero k] [IsAlgClosed Ω] [IsGalois F Ω]
    {L : IntermediateField F Ω} [FiniteDimensional F L] [IsGalois F L]
    {c : Gal(L/F) → Gal(L/F) → Lˣ} (h : Cocycle c) :
    ∃ (K : FiniteGaloisIntermediateField k (algebraicClosure k Ω)) (a : Gal(L/F) → Ωˣ),
      ∀ σ τ : Gal(Ω/F),
        (∀ x : K, σ (algebraMap (algebraicClosure k Ω) Ω x) = algebraMap (algebraicClosure k Ω) Ω x) →
        (∀ x : K, τ (algebraMap (algebraicClosure k Ω) Ω x) = algebraMap (algebraicClosure k Ω) Ω x) →
        SolvedAt L c a σ τ := by
  let D := algebraicClosure k Ω
  haveI : IsAlgClosed D := (IsAlgClosed.algebraicClosure_eq_bot_iff D Ω).mp
    (algebraicClosure.algebraicClosure_eq_bot k Ω)
  haveI : IsGalois k D := { }
  exact finite_solution k (algebraMap D Ω) (constants_cOne k F Ω D) h

end
end ConjectureE.Tsen
