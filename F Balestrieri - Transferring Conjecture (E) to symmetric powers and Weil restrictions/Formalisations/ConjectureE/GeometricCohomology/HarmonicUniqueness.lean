import ConjectureE.GeometricCohomology.HarmonicCutoff

/-! # Uniqueness of smooth representatives in local square norm -/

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

def Represents (μ : Measure E) (l : Filter ι) (u : ι → E → F) (K : Set E) (f : E → F) : Prop :=
  Continuous f ∧ ∀ L : Set E, IsCompact L → L ⊆ K →
    Tendsto (fun i => ∫ z in L, ‖u i z - f z‖ ^ 2 ∂μ) l (𝓝 0)

omit [FiniteDimensional ℝ E] in
theorem unique_ae [l.NeBot] (hK : IsCompact K) (hk : K ⊆ U) (hu : LocalSmooth U u)
    (hf : Continuous f) (hg : Continuous g)
    (h₁ : Tendsto (fun i => ∫ z in K, ‖u i z - f z‖ ^ 2 ∂μ) l (𝓝 0))
    (h₂ : Tendsto (fun i => ∫ z in K, ‖u i z - g z‖ ^ 2 ∂μ) l (𝓝 0)) :
    f =ᵐ[μ.restrict K] g := by
  have he : (∫ z in K, ‖f z - g z‖ ^ 2 ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ => sq_nonneg _)
    have h := (h₁.const_mul 2).add (h₂.const_mul 2)
    rw [mul_zero,add_zero] at h
    apply ge_of_tendsto h
    filter_upwards with i
    have hc : ContinuousOn (u i) K :=
      fun x hx => (hu i _ (hk hx)).continuousAt.continuousWithinAt
    have hp := (((hc.sub hf.continuousOn).norm.pow 2).integrableOn_compact
      (μ := μ) hK).const_mul 2
    have hq := (((hc.sub hg.continuousOn).norm.pow 2).integrableOn_compact
      (μ := μ) hK).const_mul 2
    rw [← integral_const_mul,← integral_const_mul,← integral_add hp hq]
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (hp.add hq)
    filter_upwards with z
    have ht := dist_triangle_left (f z) (g z) (u i z)
    simp only [dist_eq_norm] at ht
    simp only [Pi.add_apply]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2,
      sq_nonneg (‖u i z-f z‖ - ‖u i z-g z‖)]
  have hi := (((hf.sub hg).norm.pow 2).continuousOn.integrableOn_compact (μ := μ) hK)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp he] with z hz
  simpa [sub_eq_zero] using hz

theorem Represents.unique [l.NeBot] {L : Set E} {x : E}
    (hu : LocalSmooth U u) (hf : Represents μ l u K f) (hg : Represents μ l u L g)
    (hk : K ⊆ U) (h₁ : K ∈ 𝓝 x) (h₂ : L ∈ 𝓝 x) : f x = g x := by
  obtain ⟨ε,hε,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem h₁ h₂)
  have hc := isCompact_closedBall x ε
  have hK := h.trans inter_subset_left
  have hL := h.trans inter_subset_right
  have he := unique_ae hc (hK.trans hk) hu hf.1 hg.1 (hf.2 _ hc hK) (hg.2 _ hc hL)
  exact Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall he)
    isOpen_ball hf.1.continuousOn hg.1.continuousOn (mem_ball_self hε)

end Regularity
end Jet.Smoothing

end
end ConjectureE.GeometricCohomology
