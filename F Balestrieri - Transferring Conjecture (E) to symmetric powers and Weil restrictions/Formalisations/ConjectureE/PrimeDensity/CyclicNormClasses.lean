import ConjectureE.PrimeDensity.FrobeniusWeights
import Mathlib.RingTheory.DedekindDomain.AdicValuation

/-! # Cyclic norms at primes with prescribed Frobenius -/

open NumberField Ideal Filter IsDedekindDomain WithZero
open scoped Pointwise
namespace ConjectureE.PrimeDensity
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {L : Type} [Field L] [NumberField L]

theorem valuation_fixed (P : HeightOneSpectrum (𝓞 L)) (σ : Gal(L/ℚ))
    (h : σ • P.asIdeal = P.asIdeal) (x : L) :
    P.valuation L (σ x) = P.valuation L x := by
  have inv (a : 𝓞 L) : P.intValuation (σ • a) = P.intValuation a := by
    by_cases ha : a = 0
    · simp [ha]
    have hn : σ • a ≠ 0 := fun e => ha ((MulAction.injective σ) (e.trans (smul_zero σ).symm))
    have e (n : ℕ) : P.intValuation (σ • a) ≤ exp (-(n : ℤ)) ↔
        P.intValuation a ≤ exp (-(n : ℤ)) := by
      rw [P.intValuation_le_pow_iff_mem,P.intValuation_le_pow_iff_mem]
      have he := Ideal.smul_mem_pointwise_smul_iff (a := σ) (S := P.asIdeal ^ n) (x := a)
      rw [smul_pow',h] at he
      exact he
    apply le_antisymm
    · conv_rhs => rw [P.intValuation_eq_exp_neg_multiplicity ha]
      exact (e _).mpr (P.intValuation_eq_exp_neg_multiplicity ha).le
    · conv_rhs => rw [P.intValuation_eq_exp_neg_multiplicity hn]
      exact (e _).mp (P.intValuation_eq_exp_neg_multiplicity hn).le
  have i (a : 𝓞 L) : P.valuation L (σ (algebraMap (𝓞 L) L a)) =
      P.valuation L (algebraMap (𝓞 L) L a) := by
    change P.valuation L (algebraMap (𝓞 L) L (σ • a)) = _
    rw [P.valuation_of_algebraMap,P.valuation_of_algebraMap,inv]
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (𝓞 L) x
  rw [map_div₀,map_div₀,map_div₀,i,i]

theorem valuation_at_prime [IsGalois ℚ L] (p : Nat.Primes) (sep : Separated L p)
    (P : HeightOneSpectrum (𝓞 L)) (hp : P.asIdeal ∈ overPrimes L p) :
    P.valuation L (p.val : L) = exp (-1 : ℤ) := by
  have eq : Ideal.map (algebraMap ℤ (𝓞 L)) (primeBase p) = span {(p.val : 𝓞 L)} := by
    rw [primeBase,map_span,Set.image_singleton,map_natCast]
  have ne : (p.val : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  have h := index_one p sep hp
  rw [IsDedekindDomain.ramificationIdx_eq_multiplicity
    (by rw [eq]; exact mt span_singleton_eq_bot.mp ne) P.isPrime,eq] at h
  rw [← map_natCast (algebraMap (𝓞 L) L),P.valuation_of_algebraMap,
    P.intValuation_eq_exp_neg_multiplicity ne,h,Nat.cast_one]

theorem valuation_at_other (p q : Nat.Primes) (hne : q ≠ p) (P : HeightOneSpectrum (𝓞 L))
    (hp : P.asIdeal ∈ overPrimes L p) : P.valuation L (q.val : L) = 1 := by
  haveI := ((mem_over L p _).mp hp).2
  rw [← map_natCast (algebraMap (𝓞 L) L),P.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff]
  intro h
  have hh : (q.val : ℤ) ∈ primeBase p := (mem_of_liesOver P.asIdeal (primeBase p) _).mpr
    (by rw [map_natCast]; exact h)
  rw [primeBase,mem_span_singleton,Int.natCast_dvd_natCast] at hh
  exact hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp hh).symm)

variable {G E : Type} [Group G] [Fintype G] [Nontrivial G] [IsCyclic G] [Field E] [NumberField E]

theorem avoid_norm_in (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Algebra E L] [IsScalarTower ℚ E L] (ρ : G →* Gal(E/ℚ)) :
    ∃ᶠ p : Nat.Primes in cofinite, ∀ q : Nat.Primes, q ≠ p → ∀ x : E,
      (∏ g : G, ρ g x) ≠ (p.val : E) / (q.val : E) := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := G)
  let τ := (ρ g).liftNormal L
  apply (cyclic_frobenius τ).mono
  rintro p ⟨sep,Q,hQ,σ,hσ,eq,_⟩ q ne x e
  haveI := maximal_over L p hQ
  let P : HeightOneSpectrum (𝓞 L) := ⟨Q,inferInstance,prime_ne_zero (K := L) ⟨Q,inferInstance⟩⟩
  have ht : τ ∈ MulAction.stabilizer Gal(L/ℚ) Q :=
    Subgroup.zpowers_le.mpr hσ.mem_stabilizer (eq.symm ▸ Subgroup.mem_zpowers τ)
  have he (y : E) : P.valuation L (algebraMap E L (ρ g y)) = P.valuation L (algebraMap E L y) := by
    rw [← AlgEquiv.liftNormal_commutes (ρ g) L]
    exact valuation_fixed P τ ht _
  have hc (j : G) : P.valuation L (algebraMap E L (ρ j x)) = P.valuation L (algebraMap E L x) := by
    obtain ⟨n,rfl⟩ := hg j
    dsimp only
    induction n with
    | zero => rw [pow_zero,map_one]; rfl
    | succ n ih =>
      rw [pow_succ',map_mul,AlgEquiv.mul_apply,he,ih]
  have H := congrArg (fun y : E => P.valuation L (algebraMap E L y)) e
  dsimp only at H
  rw [map_prod,map_prod,Finset.prod_congr rfl (fun j _ => hc j),Finset.prod_const,
    Finset.card_univ,map_div₀,map_natCast,map_natCast,map_div₀,
    valuation_at_prime p sep P hQ,valuation_at_other p q ne P hQ,div_one] at H
  have hl := congrArg WithZero.log H
  rw [WithZero.log_pow,WithZero.log_exp,nsmul_eq_mul] at hl
  have d : (Fintype.card G : ℤ) ∣ (-1 : ℤ) := ⟨_,hl.symm⟩
  rw [dvd_neg] at d
  have ea : Fintype.card G ∣ 1 := by exact_mod_cast d
  exact (Fintype.one_lt_card (α := G)).not_ge (Nat.le_of_dvd Nat.one_pos ea)

/-- For any nontrivial cyclic action, infinitely many distinct norm
classes are witnessed by rational primes. -/
theorem avoid_norm (ρ : G →* Gal(E/ℚ)) :
    ∃ᶠ p : Nat.Primes in cofinite, ∀ q : Nat.Primes, q ≠ p → ∀ x : E,
      (∏ g : G, ρ g x) ≠ (p.val : E) / (q.val : E) := by
  let L := IntermediateField.normalClosure ℚ E (AlgebraicClosure E)
  haveI : NumberField L := NumberField.of_module_finite ℚ L
  exact avoid_norm_in L ρ

theorem infinite_classes (ρ : G →* Gal(E/ℚ)) {A : Type*} (f : Nat.Primes → A)
    (h : ∀ p q : Nat.Primes, f p = f q →
      ∃ x : E, (∏ g : G, ρ g x) = (p.val : E) / (q.val : E)) : Infinite A := by
  have hi := frequently_cofinite_iff_infinite.mp (avoid_norm ρ)
  haveI := Set.infinite_coe_iff.mpr hi
  refine Infinite.of_injective (fun i : ↥{p | ∀ q : Nat.Primes, q ≠ p → ∀ x : E,
    (∏ g : G, ρ g x) ≠ (p.val : E) / (q.val : E)} => f i.val) ?_
  intro a b e
  apply Subtype.ext
  obtain ⟨x,hx⟩ := h a b e
  by_contra ne
  exact a.property b (Ne.symm ne) x hx

end
end ConjectureE.PrimeDensity
