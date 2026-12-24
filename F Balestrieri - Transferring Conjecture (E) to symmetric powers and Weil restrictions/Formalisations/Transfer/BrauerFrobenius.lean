import ConjectureE.SheafLift.CyclicFactors

/-! # Separating conjugates of cyclic Brauer classes by Frobenius -/
open NumberField Ideal Filter IsDedekindDomain WithZero
open scoped Pointwise
namespace ConjectureE.Transfer.CyclicDetection
open PrimeDensity SheafLift SheafLift.Cyclic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {E B : Type} [Field E] [NumberField E] [Field B] [NumberField B]

/-- Almost all rational primes avoid the support of a fixed field element. -/
theorem avoids {x : B} (hx : x ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ P : HeightOneSpectrum (𝓞 B),
      P.asIdeal ∈ overPrimes B p → P.valuation B x = 1 := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (𝓞 B) x
  have ha : a ≠ 0 := by intro h; rw [h,map_zero,zero_div] at hx; exact hx rfl
  filter_upwards [avoids_integer ha,avoids_integer (nonZeroDivisors.ne_zero hb)]
    with p h₁ h₂ P hp
  rw [map_div₀,P.valuation_of_algebraMap,P.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff.mpr (h₁ _ hp),
    HeightOneSpectrum.intValuation_eq_one_iff.mpr (h₂ _ hp),div_one]

/-- An integral element distinguishing all the embeddings at once. -/
theorem separating (E B : Type) [Field E] [NumberField E] [Field B] [NumberField B] :
    ∃ a : 𝓞 E, Function.Injective (fun σ : E →ₐ[ℚ] B => σ a) := by
  obtain ⟨x,hx⟩ := Field.exists_primitive_element ℚ E
  obtain ⟨d,hd,hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  refine ⟨⟨d • x,hi⟩,?_⟩
  intro σ τ e
  change σ (d • x) = τ (d • x) at e
  rw [zsmul_eq_mul,map_mul,map_mul,map_intCast,map_intCast] at e
  have h := mul_left_cancel₀ (Int.cast_ne_zero.mpr hd) e
  apply AlgHom.ext
  intro y
  have hy : y ∈ IntermediateField.adjoin ℚ ({x} : Set E) := by rw [hx]; trivial
  exact IntermediateField.adjoin_induction ℚ (p := fun z _ => σ z = τ z)
    (by intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact h)
    (fun z => (σ.commutes z).trans (τ.commutes z).symm)
    (fun u v _ _ hu hv => by dsimp only at *; rw [map_add,map_add,hu,hv])
    (fun u _ hu => by dsimp only at *; rw [map_inv₀,map_inv₀,hu])
    (fun u v _ _ hu hv => by dsimp only at *; rw [map_mul,map_mul,hu,hv]) hy

/-- An algebraic integer fixed by Frobenius reduces to a rational integer. -/
theorem residue_integer {p : Nat.Primes} {P : HeightOneSpectrum (𝓞 B)}
    (hp : P.asIdeal ∈ overPrimes B p) {σ : Gal(B/ℚ)}
    (hσ : IsArithFrobAt ℤ σ P.asIdeal) {x : 𝓞 B} (hx : σ x = x) :
    ∃ r : ℕ, x - r ∈ P.asIdeal := by
  haveI := maximal_over B p hp
  haveI := ((mem_over B p _).mp hp).2
  haveI : Fact p.val.Prime := ⟨p.property⟩
  letI := Ideal.Quotient.field P.asIdeal
  haveI : CharP (𝓞 B ⧸ P.asIdeal) p.val := by
    apply (CharP.charP_iff_prime_eq_zero p.property).mpr
    rw [← map_natCast (Ideal.Quotient.mk P.asIdeal),Ideal.Quotient.eq_zero_iff_mem,
      ← map_natCast (algebraMap ℤ (𝓞 B)),← mem_of_liesOver _ (primeBase p)]
    exact Ideal.subset_span (Set.mem_singleton _)
  have he := (frob_exponent p hp _).mp hσ x
  rw [show σ • x = x from RingOfIntegers.ext hx] at he
  have h : Ideal.Quotient.mk P.asIdeal x ∈ (⊥ : Subfield (𝓞 B ⧸ P.asIdeal)) := by
    rw [Subfield.mem_bot_iff_pow_eq_self _ p.val,← map_pow]
    exact (Ideal.Quotient.eq.mpr he).symm
  rw [← ZMod.fieldRange_castHom_eq_bot p.val] at h
  obtain ⟨z,hz⟩ := h
  refine ⟨z.val,Ideal.Quotient.eq.mp ?_⟩
  rw [map_natCast,← hz,← ZMod.natCast_zmod_val z,map_natCast]
  simp

variable [IsGalois ℚ B]

/-- At infinitely many primes fixed by the prescribed automorphism,
one parameter has order one in the chosen embedding and order zero
in every other embedding. -/
theorem isolate (ι : E →ₐ[ℚ] B) (g : Gal(B/ℚ)) (hg : ∀ x, g (ι x) = ι x) :
    ∃ᶠ p : Nat.Primes in cofinite, ∃ P : HeightOneSpectrum (𝓞 B),
      P.asIdeal ∈ overPrimes B p ∧ (∀ x, P.valuation B (g x) = P.valuation B x) ∧
      ∃ u : Eˣ, P.valuation B (ι u) = exp (-1 : ℤ) ∧
        ∀ σ : E →ₐ[ℚ] B, σ ≠ ι → P.valuation B (σ u) = 1 := by
  obtain ⟨a,ha⟩ := separating E B
  have H : ∀ᶠ p : Nat.Primes in cofinite, ∀ σ : E →ₐ[ℚ] B, σ ≠ ι →
      ∀ P : HeightOneSpectrum (𝓞 B), P.asIdeal ∈ overPrimes B p →
        P.valuation B (σ a - ι a) = 1 := by
    refine eventually_all.mpr fun σ => ?_
    by_cases h : σ = ι
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    exact (avoids (sub_ne_zero.mpr (ha.ne h))).mono fun _ he _ => he
  apply ((cyclic_frobenius g).and_eventually H).mono
  rintro p ⟨⟨sep,Q,hQ,τ,hτ,eq,_⟩,good⟩
  haveI := maximal_over B p hQ
  let P : HeightOneSpectrum (𝓞 B) := ⟨Q,inferInstance,prime_ne_zero (K := B) ⟨Q,inferInstance⟩⟩
  have ht : g ∈ MulAction.stabilizer Gal(B/ℚ) Q :=
    Subgroup.zpowers_le.mpr hτ.mem_stabilizer (eq.symm ▸ Subgroup.mem_zpowers g)
  refine ⟨P,hQ,valuation_fixed P g ht,?_⟩
  let y : 𝓞 B := ⟨ι a,IsIntegral.map ι a.property⟩
  have hy : τ y = y := by
    have Hτ : τ ∈ Subgroup.zpowers g := eq ▸ Subgroup.mem_zpowers τ
    obtain ⟨r,er⟩ := (isOfFinOrder_of_finite _).mem_powers_iff_mem_zpowers.mpr Hτ
    rw [← er]
    dsimp only
    clear er
    induction r with
    | zero => rw [pow_zero]; rfl
    | succ r ih => rw [pow_succ',AlgEquiv.mul_apply,ih]; exact hg a
  obtain ⟨r,hr⟩ := residue_integer (P := P) hQ hτ hy
  have le : P.valuation B (ι a - r) ≤ exp (-1 : ℤ) := by
    have hm : y - r ∈ P.asIdeal ^ 1 := by rwa [pow_one]
    have h := (P.intValuation_le_pow_iff_mem (y-r) 1).mpr hm
    rw [← P.valuation_of_algebraMap (K := B),Nat.cast_one] at h
    change P.valuation B (algebraMap (𝓞 B) B (y-r)) ≤ _ at h
    rw [map_sub,map_natCast] at h
    exact h
  have lt : exp (-1 : ℤ) < 1 := by rw [← exp_zero,exp_lt_exp]; decide
  let c : E := ((a : E) - r)^2 + p.val
  have vp := valuation_at_prime p sep P hQ
  have hc : P.valuation B (ι c) = exp (-1 : ℤ) := by
    rw [show ι c = (ι a - r)^2 + p.val by simp [c]]
    refine ((P.valuation B).map_add_eq_of_lt_right ?_).trans vp
    rw [map_pow,vp]
    apply lt_of_le_of_lt (pow_le_pow_left₀ zero_le le _)
    rw [pow_two,← exp_add,exp_lt_exp]
    decide
  have ne : c ≠ 0 := by
    intro he
    rw [he,map_zero,map_zero] at hc
    exact exp_ne_zero hc.symm
  refine ⟨Units.mk0 c ne,hc,fun σ hσ => ?_⟩
  change P.valuation B (σ c) = 1
  have he : P.valuation B (σ a - r) = 1 := by
    rw [← sub_add_sub_cancel (σ a) (ι a) r]
    have e := good σ hσ P hQ
    exact ((P.valuation B).map_add_eq_of_lt_left ((le.trans_lt lt).trans_eq e.symm)).trans e
  rw [show σ c = (σ a - r)^2 + p.val by simp [c]]
  have hs : P.valuation B ((σ a - r)^2) = 1 := by rw [map_pow,he,one_pow]
  exact ((P.valuation B).map_add_eq_of_lt_left ((vp.trans_lt lt).trans_eq hs.symm)).trans hs

end
end ConjectureE.Transfer.CyclicDetection
