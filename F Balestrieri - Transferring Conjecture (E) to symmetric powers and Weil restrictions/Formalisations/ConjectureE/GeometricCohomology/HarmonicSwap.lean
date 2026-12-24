import ConjectureE.GeometricCohomology.HarmonicKernels

/-! # Limits of double smoothings at two fixed radii -/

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

theorem average_swap (μ : Measure E) [μ.IsAddHaarMeasure] {v : E → ℝ}
    (hw : Test w) (hv : Test v) (hf : Continuous f) (x : E) :
    average μ w (average μ v f) x = average μ v (average μ w f) x := by
  let H (s t : E) := w s • v t • f (x - s - t)
  have hc : Continuous (Function.uncurry H) :=
    (hw.cont.comp continuous_fst).smul ((hv.cont.comp continuous_snd).smul
      (hf.comp ((continuous_const.sub continuous_fst).sub continuous_snd)))
  have ht : Integrable (Function.uncurry H) (μ.prod μ) := by
    refine (hc.continuousOn.integrableOn_compact
      (hw.compact.isCompact.prod hv.compact.isCompact)).integrable_of_forall_notMem_eq_zero ?_
    intro z h
    by_cases hz : w z.1 = 0
    · simp [Function.uncurry,H,hz]
    have he : v z.2 = 0 := not_not.mp fun ht => h ⟨subset_tsupport _ hz,subset_tsupport _ ht⟩
    simp [Function.uncurry,H,he]
  simp only [average_apply,← integral_smul]
  rw [integral_integral_swap ht]
  apply integral_congr_ae
  filter_upwards with t
  apply integral_congr_ae
  filter_upwards with s
  dsimp only [H]
  rw [smul_comm,sub_right_comm]

variable {r : ℝ}

theorem UnitKernel.uniform (hw : UnitKernel μ r w)
    (hu : ∀ i, Continuous (u i)) (hf : Continuous f)
    (h : TendstoUniformly u f l) (x : E) :
    Tendsto (fun i => average μ w (u i) x) l (𝓝 (average μ w f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [Metric.tendstoUniformly_iff.mp h (ε/2) (half_pos he)] with i hi
  have H (g : E → F) (hg : Continuous g) : Integrable (fun t => w t • g (x - t)) μ :=
    hw.test.compact.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      hw.test.cont hg.locallyIntegrable x
  rw [dist_eq_norm,average_apply,average_apply,← integral_sub (H _ (hu i)) (H _ hf)]
  have hw' := hw.test.cont.integrable_of_hasCompactSupport hw.test.compact (μ := μ)
  refine (norm_integral_le_integral_norm _).trans_lt ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ => norm_nonneg _) (hw'.mul_const (ε/2)) ?_).trans_lt ?_)
  · filter_upwards with t
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw.nonneg _),← dist_eq_norm,dist_comm]
    exact mul_le_mul_of_nonneg_left (hi _).le (hw.nonneg _)
  rw [integral_mul_const,hw.mass,one_mul]
  exact half_lt_self he

theorem limit_swap [l.NeBot] {s : ℝ} {v : E → ℝ}
    (hw : UnitKernel μ r w) (hv : UnitKernel μ s v)
    (hu : ∀ i, Test (u i)) (hf : Continuous f) (hg : Continuous g)
    (hw' : TendstoUniformly (fun i => average μ w (u i)) f l)
    (hv' : TendstoUniformly (fun i => average μ v (u i)) g l) (x : E) :
    average μ w g x = average μ v f x := by
  apply tendsto_nhds_unique (hw.uniform (fun i => (hv.test.avg (hu i)).cont) hg hv' x)
  exact (hv.uniform (fun i => (hw.test.avg (hu i)).cont) hf hw' x).congr
    (fun i => average_swap μ hv.test hw.test (hu i).cont x)

end Regularity
end Jet.Smoothing

end
end ConjectureE.GeometricCohomology
