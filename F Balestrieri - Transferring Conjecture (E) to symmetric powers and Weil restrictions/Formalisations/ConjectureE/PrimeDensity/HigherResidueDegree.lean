import ConjectureE.PrimeDensity.PrimeFibres

/-! # Uniform summable bound for the higher residue degrees -/

open NumberField Ideal Filter Topology
namespace ConjectureE.PrimeDensity
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable (K : Type) [Field K] [NumberField K]

theorem logFactor_le {s : ℝ} (hs : 1 < s) {n : ℕ} (hn : 1 < n) :
    logFactor s n ≤ 2 * (n : ℝ)⁻¹ := by
  let w := weight s n
  have hw : w ≤ (n : ℝ)⁻¹ := weight_le hs.le (by omega)
  have he : 2 * w ≤ 1 := by
    have H : (n : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hn)
    linarith
  have h : 0 < 1-w := sub_pos.mpr (weight_lt_one hs hn)
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at hl
  change - Real.log (1-w) ≤ _
  apply hl.trans
  have a : (1-w)⁻¹ ≤ 1+2*w := (inv_le_iff_one_le_mul₀ h).mpr (by
    have hp : 0 ≤ w := weight_nonneg _ _
    nlinarith [mul_nonneg hp (sub_nonneg.mpr he)])
  linarith

def errorBound (p : Nat.Primes) : ℝ := Module.finrank ℚ K * (2 * (1 / (p.val : ℝ) ^ 2))

theorem error_summable : Summable (errorBound K) := by
  have h := (Real.summable_one_div_nat_pow.mpr (by decide : (1 : ℕ) < 2)).comp_injective
    (show Function.Injective (fun p : Nat.Primes => p.val) from Subtype.val_injective)
  exact (h.mul_left (2 : ℝ)).mul_left (Module.finrank ℚ K : ℝ)

theorem higher_bound {s : ℝ} (hs : 1 < s) (p : Nat.Primes) :
    0 ≤ localLog K s p - degreeOne K p * logFactor s p.val ∧
    localLog K s p - degreeOne K p * logFactor s p.val ≤ errorBound K p := by
  rw [localLog_sub]
  have pos (I : Ideal (𝓞 K)) (h : I ∈ overPrimes K p) : 1 < absNorm I :=
    prime_norm (K := K) ⟨I,maximal_over K p h⟩
  constructor
  · refine Finset.sum_nonneg fun I h => ?_
    split
    · exact le_rfl
    exact logFactor_nonneg hs (pos I h)
  refine (Finset.sum_le_card_nsmul _ _ (2 * (1 / (p.val : ℝ) ^ 2)) ?_).trans ?_
  swap
  · rw [nsmul_eq_mul,errorBound]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_over K p) (by positivity)
  intro I h
  split
  · positivity
  rename_i ne
  obtain ⟨hn,en⟩ := norm_over K p h
  have h₂ : 2 ≤ (primeBase p).inertiaDeg I := by
    by_contra! h
    rw [show (primeBase p).inertiaDeg I = 1 by omega,pow_one] at en
    exact ne en
  apply (logFactor_le hs (pos I h)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  rw [one_div]
  have hp := p.property.pos
  exact inv_anti₀ (by positivity) (by exact_mod_cast
    (Nat.pow_le_pow_right hp h₂).trans_eq en.symm)

def remainder (s : ℝ) (p : Nat.Primes) :=
  localLog K s p - degreeOne K p * logFactor s p.val

theorem remainder_summable {s : ℝ} (hs : 1 < s) : Summable (remainder K s) :=
  Summable.of_nonneg_of_le (fun p => (higher_bound K hs p).1) (fun p => (higher_bound K hs p).2)
    (error_summable K)

end
end ConjectureE.PrimeDensity
