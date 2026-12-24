import ConjectureE.PrimeDensity.IdealSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Removing prime ideal multiples in the Dedekind zeta function -/

open NumberField Ideal Filter Topology
namespace ConjectureE.PrimeDensity
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable (K : Type) [Field K] [NumberField K]

abbrev PrimeIdeal := {P : Ideal (𝓞 K) // P.IsMaximal}

variable {K}

theorem prime_ne_zero (P : PrimeIdeal K) : P.val ≠ 0 :=
  Ring.ne_bot_of_isMaximal_of_not_isField P.property (RingOfIntegers.not_isField K)

theorem prime_norm (P : PrimeIdeal K) : 1 < absNorm P.val := by
  have hn := mt absNorm_eq_zero_iff.mp (prime_ne_zero P)
  have he := mt absNorm_eq_one_iff.mp P.property.ne_top
  omega

def remaining (S : Finset (PrimeIdeal K)) : Set (Ideal (𝓞 K)) :=
  {I | ∀ P ∈ S, ¬ P.val ∣ I}

def sift (s : ℝ) (S : Finset (PrimeIdeal K)) :=
  (remaining S).indicator fun I => weight s (absNorm I)

theorem remaining_mul {P : PrimeIdeal K} {S : Finset (PrimeIdeal K)} (h : P ∉ S)
    (I : Ideal (𝓞 K)) : P.val * I ∈ remaining S ↔ I ∈ remaining S := by
  constructor
  · intro H Q hq d
    exact H Q hq (dvd_mul_of_dvd_right d _)
  · intro H Q hq d
    have pr := prime_of_isPrime (prime_ne_zero Q) Q.property.isPrime
    rcases pr.dvd_or_dvd d with e|e
    · have he : P = Q := Subtype.ext (P.property.eq_of_le Q.property.ne_top (dvd_iff_le.mp e))
      exact h (he.symm ▸ hq)
    exact H Q hq e

theorem sift_mul (s : ℝ) {P : PrimeIdeal K} {S : Finset (PrimeIdeal K)} (h : P ∉ S)
    (I : Ideal (𝓞 K)) : sift s S (P.val * I) = weight s (absNorm P.val) * sift s S I := by
  classical
  by_cases hi : I ∈ remaining S
  · rw [sift,Set.indicator_of_mem ((remaining_mul h I).mpr hi),
      Set.indicator_of_mem hi,map_mul,weight_mul]
  rw [sift,Set.indicator_of_notMem (mt (remaining_mul h I).mp hi),
    Set.indicator_of_notMem hi,mul_zero]

open Classical in
theorem sift_product {s : ℝ} (hs : Summable (fun I : Ideal (𝓞 K) => weight s (absNorm I)))
    (S : Finset (PrimeIdeal K)) :
    ∑' I, sift s S I = (∏ P ∈ S, (1 - weight s (absNorm P.val))) * zeta K s := by
  induction S using Finset.induction_on with
  | empty =>
    have h : remaining (∅ : Finset (PrimeIdeal K)) = Set.univ := by ext; simp [remaining]
    simp only [sift,h,Set.indicator_univ,Finset.prod_empty,one_mul,zeta]
  | @insert P S h ih =>
    let g := sift s S
    let M := {I : Ideal (𝓞 K) | P.val ∣ I}
    let m := M.indicator g
    have hg : Summable g := hs.indicator _
    have hm : Summable m := hg.indicator _
    have he (I : Ideal (𝓞 K)) : sift s (insert P S) I = g I - m I := by
      by_cases d : P.val ∣ I
      · have hn : I ∉ remaining (insert P S) := fun H => H P (Finset.mem_insert_self _ _) d
        rw [sift,Set.indicator_of_notMem hn,show m I = g I from Set.indicator_of_mem (s := M) (a := I) d g,sub_self]
      have eq : I ∈ remaining (insert P S) ↔ I ∈ remaining S := by simp [remaining,d]
      rw [show m I = 0 from Set.indicator_of_notMem (s := M) (a := I) d g,sub_zero]
      simp only [sift,g,Set.indicator_apply,eq]
    have rel : ∑' I, m I = weight s (absNorm P.val) * ∑' I, g I := by
      have sub : Function.support m ⊆ Set.range (fun I => P.val * I) := by
        intro I hi
        have d : P.val ∣ I := of_not_not fun d => hi (Set.indicator_of_notMem (s := M) (a := I) d g)
        obtain ⟨J,hJ⟩ := d
        exact ⟨J,hJ.symm⟩
      rw [← (mul_right_injective₀ (prime_ne_zero P)).tsum_eq sub,← tsum_mul_left]
      exact tsum_congr fun I => (Set.indicator_of_mem (s := M) (a := P.val * I) (dvd_mul_right P.val I) g).trans (sift_mul s h I)
    simp_rw [he]
    rw [hg.tsum_sub hm,rel,Finset.prod_insert h,mul_assoc,← ih,sub_mul,one_mul]

theorem sift_limit {s : ℝ} (hs : Summable (fun I : Ideal (𝓞 K) => weight s (absNorm I))) :
    Tendsto (fun S : Finset (PrimeIdeal K) => ∑' I, sift s S I) atTop (𝓝 1) := by
  classical
  let g (I : Ideal (𝓞 K)) : ℝ := if I = ⊤ then 1 else 0
  have he : ∑' I, g I = 1 := by simp [g]
  rw [← he]
  apply tendsto_tsum_of_dominated_convergence hs
  · intro I
    apply tendsto_nhds_of_eventually_eq
    by_cases h : I = ⊤
    · subst I
      filter_upwards with S
      have m : (⊤ : Ideal (𝓞 K)) ∈ remaining S := by
        intro P _ d
        exact P.property.ne_top (top_unique (dvd_iff_le.mp d))
      rw [sift,Set.indicator_of_mem m,absNorm_eq_one_iff.mpr rfl]
      simp [weight,g]
    obtain ⟨P,hP,hI⟩ := Ideal.exists_le_maximal I h
    let Q : PrimeIdeal K := ⟨P,hP⟩
    filter_upwards [eventually_ge_atTop ({Q} : Finset (PrimeIdeal K))] with S hS
    have m : I ∉ remaining S := fun hr => hr Q (hS (Finset.mem_singleton_self Q)) (dvd_iff_le.mpr hI)
    rw [sift,Set.indicator_of_notMem m,show g I = 0 from if_neg h]
  · filter_upwards with S I
    rw [sift,Set.indicator_apply]
    split
    · exact le_of_eq (Real.norm_of_nonneg (weight_nonneg _ _))
    rw [norm_zero]
    exact weight_nonneg _ _

def logFactor (s : ℝ) (n : ℕ) := -Real.log (1 - weight s n)

theorem weight_lt_one {s : ℝ} (hs : 1 < s) {n : ℕ} (hn : 1 < n) :
    weight s n < 1 :=
  (weight_le hs.le (by omega : 0 < n)).trans_lt
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast hn))

theorem logFactor_nonneg {s : ℝ} (hs : 1 < s) {n : ℕ} (hn : 1 < n) :
    0 ≤ logFactor s n :=
  neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr (weight_lt_one hs hn).le)
    (sub_le_self _ (weight_nonneg _ _)))

theorem zeta_pos {s : ℝ} (hs : Summable (fun I : Ideal (𝓞 K) => weight s (absNorm I))) :
    0 < zeta K s := by
  apply hs.tsum_pos (fun _ => weight_nonneg _ _) ⊤
  rw [absNorm_eq_one_iff.mpr rfl]
  simp [weight]

/-- Logarithmic Euler product over all nonzero prime ideals. The proof
only uses convergence at the chosen exponent. -/
theorem ideal_euler {s : ℝ} (h : 1 < s)
    (hs : Summable (fun I : Ideal (𝓞 K) => weight s (absNorm I))) :
    HasSum (fun P : PrimeIdeal K => logFactor s (absNorm P.val)) (Real.log (zeta K s)) := by
  have he := (Real.continuousAt_log one_ne_zero).tendsto.comp (sift_limit hs)
  have he' := (tendsto_const_nhds (x := Real.log (zeta K s))).sub he
  rw [Real.log_one,sub_zero] at he'
  apply he'.congr
  intro S
  have hn : ∀ P ∈ S, 1 - weight s (absNorm P.val) ≠ 0 :=
    fun P _ => (sub_pos.mpr (weight_lt_one h (prime_norm P))).ne'
  simp only [Function.comp_apply,sift_product hs,
    Real.log_mul (Finset.prod_ne_zero_iff.mpr hn) (zeta_pos hs).ne',Real.log_prod hn,
    logFactor,Finset.sum_neg_distrib]
  ring

end
end ConjectureE.PrimeDensity
