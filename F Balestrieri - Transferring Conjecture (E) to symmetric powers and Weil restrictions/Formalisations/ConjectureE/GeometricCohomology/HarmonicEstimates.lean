import ConjectureE.GeometricCohomology.Jets.CompactCutoff

/-! # Uniform estimates for convolution and its first derivative -/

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

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem test_smul (hf : Test f) (c : ℝ) : Test (c • f) :=
  ⟨contDiff_const.smul hf.smooth,hf.compact.smul_left⟩

omit [FiniteDimensional ℝ E] [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] in
theorem square_smul (μ : Measure E) (f : E → F) (c : ℝ) :
    square μ (c • f) = c^2 * square μ f := by
  simp only [square,Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,integral_const_mul]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem average_smul (μ : Measure E) (w : E → ℝ) (f : E → F) (c : ℝ) :
    average μ w (c • f) = c • average μ w f := by
  funext x
  rw [Pi.smul_apply,average_apply,average_apply,← integral_smul]
  exact integral_congr_ae (Eventually.of_forall fun _ => smul_comm _ _ _)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem uniform_bound (μ : Measure E) (T : (E → F) → E → G)
    (hT : ∀ f, Test f → ∀ c : ℝ, T (c • f) = c • T f)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ f, Test f → ∀ x, ‖T f x‖ ≤ B + square μ f)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ f, Test f → square μ f < δ → ∀ x, ‖T f x‖ < ε := by
  let c := (B+1)/ε
  have hc : 0 < c := by unfold c;positivity
  refine ⟨1/c^2,by positivity,fun f hf hs x => ?_⟩
  have h := hb _ (test_smul hf c) x
  rw [hT f hf,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hc,square_smul] at h
  have he : c * ε = B + 1 := div_mul_cancel₀ _ hε.ne'
  exact (mul_lt_mul_iff_right₀ hc).mp (h.trans_lt
    (by rw [he];exact add_lt_add_right ((lt_div_iff₀' (by positivity)).mp hs) _))

end Regularity
end Jet.Smoothing

end
end ConjectureE.GeometricCohomology
