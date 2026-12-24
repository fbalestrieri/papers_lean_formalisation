import ConjectureE.GeometricCohomology.HarmonicEstimates

/-! # Square convergence for general compactly supported mollifiers -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Jet.Smoothing

open MeasureTheory Topology Filter Metric Set
open scoped ContDiff Convolution Topology Pointwise
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {ι : Type} {l : Filter ι}
    {u : ι → E → F} {f g : E → F} {w : E → ℝ} {K U : Set E}

namespace Regularity

structure UnitKernel (μ : Measure E) (r : ℝ) (w : E → ℝ) : Prop where
  test : Test w
  support : Function.support w ⊆ ball 0 r
  mass : ∫ t, w t ∂μ = 1
  nonneg : ∀ t, 0 ≤ w t

variable {r : ℝ}

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem UnitKernel.buffer (hw : UnitKernel μ r w) (hr : r ≤ 1) :
    Function.support (average μ w f - f) ⊆ closedBall 0 1 + tsupport f := by
  intro x hx
  by_cases h : f x = 0
  · have hs : x ∈ Function.support (average μ w f) := by
      intro he
      exact hx (by rw [Pi.sub_apply,he,h,sub_self])
    exact Set.add_subset_add (hw.support.trans
      ((ball_subset_ball hr).trans ball_subset_closedBall)) (subset_tsupport _)
        (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hs)
  exact Set.mem_add.mpr ⟨0,mem_closedBall_self zero_le_one,x,subset_tsupport _ h,zero_add _⟩

theorem UnitKernel.control [CompleteSpace F] (hw : UnitKernel μ r w) (hf : Test f)
    {C : ℝ} (hC : 0 < C) (h : ∀ x, ‖fderiv ℝ f x‖ ≤ C) (hr : 0 < r) (x : E) :
    ‖(average μ w f - f) x‖ ≤ C * r := by
  rw [Pi.sub_apply,← dist_eq_norm]
  apply dist_convolution_le (mul_nonneg hC.le hr.le) hw.support hw.nonneg hw.mass
    hf.cont.aestronglyMeasurable
  intro y hy
  rw [dist_eq_norm]
  have he := hf.oscillation h y (y-x)
  rw [sub_sub_cancel] at he
  exact he.trans (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (mem_ball.mp hy).le) hC.le)

variable {κ : ℝ → E → ℝ} (hk : ∀ r > 0, UnitKernel μ r (κ r))

include hk in
theorem approximate [CompleteSpace F] (hf : Test f) :
    Tendsto (fun r : ℝ => square μ (average μ (κ r) f - f)) (𝓝[>] 0) (𝓝 0) := by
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
  exact square_bound hs ((hk r hr).buffer (le_of_lt h₁)) ((hk r hr).control hf hC h hr)

include hk in
theorem smooth_approximation [l.NeBot] [CompleteSpace F]
    (hu : ∀ i, Test (u i)) (hc : CauchySquare μ l u) :
    Tendsto (fun z : ℝ × ι => square μ (average μ (κ z.1) (u z.2) - u z.2))
      (iter l) (𝓝 0) := by
  refine hc.transfer hu (fun r f => average μ (κ r) f - f)
    (fun r hr _ hf => ((hk r hr).test.avg hf).sub hf)
    (fun r hr f g hf hg => ?_) (show (0:ℝ) < 4 by norm_num) (fun f hf r hr => ?_)
    (fun _ hf => approximate hk hf)
  · dsimp only
    rw [(hk r hr).test.average_sub hf hg]
    abel
  have hw := (hk r hr).test
  have ha := young hw.cont hw.compact (hk r hr).nonneg (hk r hr).mass hf.cont hf.compact
  refine (square_sub (hw.avg hf).cont (hw.avg hf).compact hf.cont hf.compact).trans ?_
  linarith

end Regularity
end Jet.Smoothing

end
end ConjectureE.GeometricCohomology
