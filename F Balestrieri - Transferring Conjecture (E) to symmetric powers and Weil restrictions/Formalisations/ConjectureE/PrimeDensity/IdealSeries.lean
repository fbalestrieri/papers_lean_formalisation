import Mathlib.NumberTheory.NumberField.DedekindZeta

/-! # The real Dirichlet series of integral ideals at its pole -/

open NumberField Ideal Filter Topology
namespace ConjectureE.PrimeDensity
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable (K : Type) [Field K] [NumberField K]

def weight (s : ℝ) (n : ℕ) : ℝ := ((n : ℝ) ^ s)⁻¹

theorem weight_nonneg (s : ℝ) (n : ℕ) : 0 ≤ weight s n :=
  inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem weight_zero {s : ℝ} (hs : 1 < s) : weight s 0 = 0 := by
  rw [weight,Nat.cast_zero,Real.zero_rpow (by linarith : s ≠ 0),inv_zero]

theorem weight_mul (s : ℝ) (a b : ℕ) :
    weight s (a*b) = weight s a * weight s b := by
  rw [weight,weight,weight,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    mul_inv]

theorem weight_le {s : ℝ} (hs : 1 ≤ s) {n : ℕ} (hn : 0 < n) :
    weight s n ≤ (n : ℝ)⁻¹ := by
  apply inv_anti₀ (Nat.cast_pos.mpr hn)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
    (show (1 : ℝ) ≤ n by exact_mod_cast hn) hs

abbrev normFibre (n : ℕ) := {I : Ideal (𝓞 K) // absNorm I = n}

def zeta (s : ℝ) := ∑' I : Ideal (𝓞 K), weight s (absNorm I)

theorem grouped_term {s : ℝ} (hs : 1 < s) (n : ℕ) :
    LSeries.term (fun m => Nat.card (normFibre K m)) s n =
      ((∑' I : normFibre K n, weight s (absNorm I.val) : ℝ) : ℂ) := by
  have he (I : normFibre K n) : weight s (absNorm I.val) = weight s n := congrArg _ I.property
  simp_rw [he,tsum_const,nsmul_eq_mul]
  by_cases hn : n = 0
  · rw [hn,LSeries.term_zero,weight_zero hs,mul_zero,Complex.ofReal_zero]
  rw [LSeries.term_of_ne_zero hn,weight,Complex.ofReal_mul,Complex.ofReal_inv,
    Complex.ofReal_cpow (Nat.cast_nonneg _),Complex.ofReal_natCast,Complex.ofReal_natCast,
    div_eq_mul_inv]

/-- At every nonzero value of the series, regrouping by the norm
recovers the convergent sum indexed by integral ideals. -/
theorem ideal_series {s : ℝ} (hs : 1 < s) (hz : dedekindZeta K s ≠ 0) :
    Summable (fun I : Ideal (𝓞 K) => weight s (absNorm I)) ∧
      dedekindZeta K s = ↑(zeta K s) := by
  let e := Equiv.sigmaFiberEquiv (absNorm : Ideal (𝓞 K) → ℕ)
  let g (I : Ideal (𝓞 K)) := weight s (absNorm I)
  have hc : LSeriesSummable (fun n => Nat.card (normFibre K n)) s :=
    of_not_not fun h => hz (LSeries.eq_zero_of_not_LSeriesSummable _ _ h)
  have ht : Summable (fun n => ∑' I : normFibre K n, g I.val) := by
    apply Complex.summable_ofReal.mp
    exact (show Summable (LSeries.term _ _) from hc).congr (grouped_term K hs)
  have H : Summable (g ∘ e) := by
    refine (summable_sigma_of_nonneg (fun _ => weight_nonneg _ _)).mpr ⟨?_,ht⟩
    intro n
    haveI : Finite (normFibre K n) := (finite_setOf_absNorm_eq n).to_subtype
    letI := Fintype.ofFinite (normFibre K n)
    exact (hasSum_fintype _).summable
  refine ⟨e.summable_iff.mp H,?_⟩
  change LSeries _ _ = ↑(∑' I, g I)
  rw [← e.tsum_eq g,show (∑' x, g (e x)) = _ from H.tsum_sigma,Complex.ofReal_tsum]
  exact tsum_congr (grouped_term K hs)

theorem gt_one : ∀ᶠ s in 𝓝[>] (1 : ℝ), 1 < s := self_mem_nhdsWithin

theorem series_ne : ∀ᶠ s : ℝ in 𝓝[>] 1, dedekindZeta K s ≠ 0 := by
  have h := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
    (b₂ := 0) (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))
  exact h.mono fun s hs => right_ne_zero_of_mul hs

theorem summable_ideals :
    ∀ᶠ s in 𝓝[>] (1 : ℝ), Summable (fun I : Ideal (𝓞 K) => weight s (absNorm I)) := by
  filter_upwards [gt_one,series_ne K] with s hs h
  exact (ideal_series K hs h).1

theorem residue :
    Tendsto (fun s : ℝ => (s-1) * zeta K s) (𝓝[>] 1) (𝓝 (dedekindZeta_residue K)) := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  apply h.congr'
  filter_upwards [gt_one,series_ne K] with s hs hz
  simp only [Function.comp_apply,(ideal_series K hs hz).2,← Complex.ofReal_one,
    ← Complex.ofReal_sub,← Complex.ofReal_mul,Complex.ofReal_re]

end
end ConjectureE.PrimeDensity
