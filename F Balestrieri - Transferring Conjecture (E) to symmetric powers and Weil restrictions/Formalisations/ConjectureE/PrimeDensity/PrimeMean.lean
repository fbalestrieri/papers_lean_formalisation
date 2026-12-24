import ConjectureE.PrimeDensity.HigherResidueDegree

/-! # Mean number of degree-one primes of a number field -/

open NumberField Ideal Filter Topology
namespace ConjectureE.PrimeDensity
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable (K : Type) [Field K] [NumberField K]

def scale (s : ℝ) := -Real.log (s - 1)

def mass (s : ℝ) (p : Nat.Primes) : ℝ := logFactor s p.val / scale s

theorem scale_top : Tendsto scale (𝓝[>] 1) atTop := by
  apply tendsto_neg_atBot_atTop.comp
  apply Real.tendsto_log_nhdsGT_zero.comp
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,gt_one.mono fun s hs => sub_pos.mpr hs⟩
  simpa only [sub_self] using (tendsto_nhdsWithin_of_tendsto_nhds
    (s := Set.Ioi (1 : ℝ)) (tendsto_id (x := (𝓝 (1 : ℝ))))).sub_const 1

theorem scale_pos : ∀ᶠ s in 𝓝[>] 1, 0 < scale s := scale_top.eventually (eventually_gt_atTop 0)

theorem mass_zero (p : Nat.Primes) : Tendsto (fun s => mass s p) (𝓝[>] 1) (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := 2 * (p.val : ℝ)⁻¹)).div_atTop scale_top)
  · filter_upwards [gt_one,scale_pos] with s h hs
    exact div_nonneg (logFactor_nonneg h p.property.one_lt) hs.le
  filter_upwards [gt_one,scale_pos] with s h hs
  exact div_le_div_of_nonneg_right (logFactor_le h p.property.one_lt) hs.le

theorem log_residue :
    Tendsto (fun s => Real.log (zeta K s) / scale s) (𝓝[>] 1) (𝓝 1) := by
  have H := (((residue K).log (dedekindZeta_residue_ne_zero K)).div_atTop scale_top).add_const 1
  rw [zero_add] at H
  apply H.congr'
  filter_upwards [gt_one,scale_pos,summable_ideals K] with s h hs hsum
  rw [Real.log_mul (sub_pos.mpr h).ne' (zeta_pos hsum).ne',
    show Real.log (s-1) = - scale s from (neg_neg _).symm,add_div,neg_div,div_self hs.ne']
  ring

theorem error_zero :
    Tendsto (fun s => (∑' p, remainder K s p) / scale s) (𝓝[>] 1) (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := ∑' p, errorBound K p)).div_atTop scale_top)
  · filter_upwards [gt_one,scale_pos] with s h hs
    exact div_nonneg (tsum_nonneg fun p => (higher_bound K h p).1) hs.le
  filter_upwards [gt_one,scale_pos] with s h hs
  exact div_le_div_of_nonneg_right ((remainder_summable K h).tsum_le_tsum
    (fun p => (higher_bound K h p).2) (error_summable K)) hs.le

/-- Prime average with the logarithmic Euler weights. A fixed finite
set of rational primes has zero mass in the limit. -/
structure Mean (f : Nat.Primes → ℝ) (a : ℝ) : Prop where
  summable : ∀ᶠ s in 𝓝[>] 1, Summable (fun p => f p * mass s p)
  limit : Tendsto (fun s => ∑' p, f p * mass s p) (𝓝[>] 1) (𝓝 a)

theorem degree_one_series {s : ℝ} (h : 1 < s)
    (hs : Summable (fun I : Ideal (𝓞 K) => weight s (absNorm I))) :
    HasSum (fun p => degreeOne K p * mass s p)
      ((Real.log (zeta K s) - ∑' p, remainder K s p) / scale s) := by
  have H := ((prime_euler K h hs).sub (remainder_summable K h).hasSum).div_const (scale s)
  simpa only [remainder,sub_sub_cancel,mass,← mul_div_assoc] using H

/-- The expected number of prime ideals of absolute norm p tends to
one, independently of the field and the number of its embeddings. -/
theorem degree_one_mean : Mean (fun p => degreeOne K p) 1 := by
  constructor
  · filter_upwards [gt_one,summable_ideals K] with s h hs
    exact (degree_one_series K h hs).summable
  have H := (log_residue K).sub (error_zero K)
  rw [sub_zero] at H
  apply H.congr'
  filter_upwards [gt_one,summable_ideals K] with s h hs
  rw [← sub_div]
  exact (degree_one_series K h hs).tsum_eq.symm

end
end ConjectureE.PrimeDensity
