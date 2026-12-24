import ConjectureE.GeometricCohomology.HarmonicEquation

/-! # Local convergence from stabilization of the regularized limits -/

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

omit [FiniteDimensional ℝ E] in
theorem local_error (μ : Measure E) [μ.IsAddHaarMeasure] (hK : IsCompact K)
    {t : E → F} (hs : Test (t - f)) {δ : ℝ} (hg : ∀ x ∈ K, dist (g x) (t x) < δ) :
    (∫ x in K, ‖f x - g x‖ ^ 2 ∂μ) ≤ 2 * square μ (t - f) + 2 * μ.real K * δ^2 := by
  have hc := square_integrable (μ := μ) hs.cont hs.compact
  have hi : IntegrableOn (fun x => 2 * ‖(t - f) x‖ ^ 2 + 2 * δ^2) K μ :=
    (hc.integrableOn.const_mul _).add (integrableOn_const hK.measure_lt_top.ne)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hi ?_).trans ?_
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have H := dist_triangle (g x) (t x) (f x)
    rw [Pi.sub_apply,← dist_eq_norm,dist_comm,← dist_eq_norm]
    have h := (add_lt_add_left (hg x hx) (dist (t x) (f x))).le
    nlinarith only [pow_le_pow_left₀ dist_nonneg (H.trans h) 2,
      sq_nonneg (δ - dist (t x) (f x))]
  rw [integral_add (hc.integrableOn.const_mul _)
    (integrableOn_const hK.measure_lt_top.ne),integral_const_mul,
    setIntegral_const,smul_eq_mul,← mul_assoc,mul_comm (μ.real K)]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hc (Eventually.of_forall fun _ => sq_nonneg _)) (by norm_num)) _

theorem stabilized [CompleteSpace F] [l.NeBot] (hK : IsCompact K)
    (hu : ∀ i, Test (u i)) (hc : CauchySquare μ l u)
    {κ : ℝ → E → ℝ} (hk : ∀ r > 0, UnitKernel μ r (κ r))
    (hf : ∀ᶠ r in 𝓝[>] 0, ∃ v, TendstoUniformly (fun i => average μ (κ r) (u i)) v l ∧
        EqOn f v K) :
    Tendsto (fun i => ∫ x in K, ‖u i x - f x‖ ^ 2 ∂μ) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have ht := (smooth_approximation hk hu hc).eventually (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity))
  rw [eventually_curry_iff] at ht
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨r,⟨v,hv,hv'⟩,hr,ht⟩ := (hf.and (hp.and ht)).exists
  have hz : Tendsto (fun δ : ℝ => 2 * μ.real K * δ^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun δ : ℝ => 2 * μ.real K * δ^2) by fun_prop).continuousWithinAt
      (s := Ioi (0 : ℝ)) (x := 0) |>.tendsto
  obtain ⟨δ,hδ,heδ⟩ := (hp.and (hz.eventually (gt_mem_nhds
    (show (0:ℝ) < ε/2 by positivity)))).exists
  filter_upwards [ht,Metric.tendstoUniformly_iff.mp hv δ hδ] with i hi hi'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  refine (local_error μ hK (((hk r hr).test.avg (hu i)).sub (hu i))
    (fun x hx => by rw [hv' hx];exact hi' x)).trans_lt ?_
  change square μ (average μ (κ r) (u i) - u i) < ε/4 at hi
  change 2 * μ.real K * δ^2 < ε/2 at heδ
  linarith

end Regularity
end Jet.Smoothing

end
end ConjectureE.GeometricCohomology
