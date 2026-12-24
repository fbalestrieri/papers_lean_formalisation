import ConjectureE.GeometricCohomology.Jets.Mollifier

/-! # Square-norm convergence of compactly supported smooth approximations -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

namespace Smoothing

open MeasureTheory Topology Filter Metric Set
open scoped ContDiff Convolution Topology
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]

open scoped Pointwise

variable {f g : E → F} {r : ℝ} {S : Set E}

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem square_bound (hs : IsCompact S) {c : ℝ} (hf : Function.support f ⊆ S)
    (h : ∀ x, ‖f x‖ ≤ c) : square μ f ≤ μ.real S * c^2 := by
  rw [← smul_eq_mul,← integral_indicator_const _ hs.measurableSet]
  apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => sq_nonneg _))
    ((integrable_indicator_iff hs.measurableSet).mpr (integrableOn_const hs.measure_lt_top.ne))
  filter_upwards with x
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    exact pow_le_pow_left₀ (norm_nonneg _) (h x) 2
  rw [indicator_of_notMem hx,show f x = 0 from not_not.mp (fun h => hx (hf h))]
  simp

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem square_sub (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (hg' : HasCompactSupport g) :
    square μ (f-g) ≤ 2 * square μ f + 2 * square μ g := by
  unfold square
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((square_integrable hf hf').const_mul _)
      ((square_integrable hg hg').const_mul _)]
  apply integral_mono (square_integrable (hf.sub hg) (hf'.sub hg'))
    (((square_integrable hf hf').const_mul _).add ((square_integrable hg hg').const_mul _))
  intro x
  simp only [Pi.add_apply]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f x) (g x)) 2).trans
    (by nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)])

theorem average_support (hr : 0 < r) (hr' : r ≤ 1) :
    Function.support (average μ (kernel μ r) f - f) ⊆ closedBall 0 1 + tsupport f := by
  intro x hx
  by_cases h : f x = 0
  · have hs : x ∈ Function.support (average μ (kernel μ r) f) := by
      intro he
      exact hx (by rw [Pi.sub_apply,he,h,sub_self])
    exact Set.add_subset_add ((kernel_support μ hr).trans
      ((ball_subset_ball hr').trans ball_subset_closedBall)) (subset_tsupport _)
        (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hs)
  exact Set.mem_add.mpr ⟨0,mem_closedBall_self zero_le_one,x,subset_tsupport _ h,zero_add _⟩

theorem Test.average_distance [CompleteSpace F] (hf : Test f)
    {C : ℝ} (hC : 0 < C) (h : ∀ x, ‖fderiv ℝ f x‖ ≤ C) (hr : 0 < r) (x : E) :
    ‖(average μ (kernel μ r) f - f) x‖ ≤ C * r := by
  rw [Pi.sub_apply,← dist_eq_norm]
  apply dist_convolution_le (mul_nonneg hC.le hr.le) (kernel_support μ hr)
    (kernel_nonneg μ hr) (kernel_integral μ hr) hf.cont.aestronglyMeasurable
  intro y hy
  rw [dist_eq_norm]
  have he := hf.oscillation h y (y-x)
  rw [sub_sub_cancel] at he
  exact he.trans (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (mem_ball.mp hy).le) hC.le)

theorem Test.approximate [CompleteSpace F] (hf : Test f) (μ : Measure E) [μ.IsAddHaarMeasure] :
    Tendsto (fun r : ℝ => square μ (average μ (kernel μ r) f - f)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := hf.der.bound
  let S := closedBall (0 : E) 1 + tsupport f
  have hs : IsCompact S := (isCompact_closedBall _ _).add hf.compact.isCompact
  have he : Tendsto (fun r : ℝ => μ.real S * (C * r)^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((continuous_const.mul
      ((continuous_const.mul continuous_id).pow 2)) : Continuous
        (fun r : ℝ => μ.real S * (C * r)^2)).continuousWithinAt
          (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ => square_nonneg _ _) ?_ he
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with r hr h₁
  exact square_bound hs (average_support hr (le_of_lt h₁)) (hf.average_distance hC h hr)

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
