import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-! # Euclidean smoothing and a quadratic bound for convolution -/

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

def square (μ : Measure E) (f : E → F) : ℝ := ∫ x, ‖f x‖^2 ∂μ

def average (μ : Measure E) (w : E → ℝ) (f : E → F) : E → F :=
  w ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f

variable {w : E → ℝ} {f : E → F} {g : E → G}

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [NormedSpace ℝ F] [BorelSpace E]
  [μ.IsAddHaarMeasure] [NormedAddCommGroup E] in
theorem square_nonneg (μ : Measure E) (f : E → F) : 0 ≤ square μ f :=
  integral_nonneg (fun _ => sq_nonneg _)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem average_apply (μ : Measure E) (w : E → ℝ) (f : E → F) (x : E) :
    average μ w f x = ∫ y, w y • f (x-y) ∂μ := convolution_lsmul

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [NormedSpace ℝ F] [MeasurableSpace E]
  [BorelSpace E] in
theorem square_support (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => ‖f x‖^2) :=
  hf.comp_left (g := fun z => ‖z‖^2) (by simp)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem square_integrable (h : Continuous f) (hf : HasCompactSupport f) :
    Integrable (fun x => ‖f x‖^2) μ :=
  (h.norm.pow 2).integrable_of_hasCompactSupport (square_support hf)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem weighted (hw : Continuous w) (hc : HasCompactSupport w) (hn : ∀ t, 0 ≤ w t)
    (hi : 0 < ∫ t, w t ∂μ) {u : E → ℝ} (hu : Continuous u) :
    (∫ t, w t * u t ∂μ)^2 ≤ (∫ t, w t ∂μ) * ∫ t, w t * (u t)^2 ∂μ := by
  let a := ∫ t, w t ∂μ
  let b := ∫ t, w t * u t ∂μ
  have ha : Integrable w μ := hw.integrable_of_hasCompactSupport hc
  have hb : Integrable (fun t => w t * u t) μ :=
    (hw.mul hu).integrable_of_hasCompactSupport (hc.mul_right (f' := u))
  have hd : Integrable (fun t => w t * u t^2) μ :=
    (hw.mul (hu.pow 2)).integrable_of_hasCompactSupport (hc.mul_right (f' := fun t => u t^2))
  have h : 0 ≤ ∫ t, a^2 * (w t * u t^2) - (2*a*b) * (w t * u t) + b^2 * w t ∂μ := by
    apply integral_nonneg
    intro t
    simp only [Pi.zero_apply]
    nlinarith only [mul_nonneg (hn t) (sq_nonneg (a * u t - b))]
  have he : Integrable (fun t => a^2 * (w t * u t^2) - (2*a*b) * (w t * u t)) μ :=
    (hd.const_mul _).sub (hb.const_mul _)
  rw [integral_add he (ha.const_mul _),
    integral_sub (hd.const_mul _) (hb.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul] at h
  apply le_of_mul_le_mul_left _ hi
  unfold a b at h
  linarith

omit [NormedSpace ℝ F] [NormedSpace ℝ G] in
/-- Young's inequality in a form for variable-coefficient kernels. -/
theorem dominated (hw : Continuous w) (hc : HasCompactSupport w) (hn : ∀ t, 0 ≤ w t)
    (hi : 0 < ∫ t, w t ∂μ) (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (hg' : HasCompactSupport g)
    (h : ∀ x, ‖g x‖ ≤ ∫ t, w t * ‖f (x-t)‖ ∂μ) :
    square μ g ≤ (∫ t, w t ∂μ)^2 * square μ f := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  let u := fun x => ‖f x‖^2
  have hue : Continuous u := hf.norm.pow _
  have hus : HasCompactSupport u := square_support hf'
  have hu : Integrable u μ := square_integrable hf hf'
  have hv : Integrable w μ := hw.integrable_of_hasCompactSupport hc
  have hi' : Integrable (w ⋆[L,μ] u) μ :=
    (hus.continuous_convolution_right L hv.locallyIntegrable hue).integrable_of_hasCompactSupport
      (hc.convolution L hus)
  have he (x : E) : ‖g x‖^2 ≤ (∫ t, w t ∂μ) * (w ⋆[L,μ] u) x :=
    (pow_le_pow_left₀ (norm_nonneg _) (h x) 2).trans
      (weighted hw hc hn hi (hf.comp (continuous_const.sub continuous_id) |>.norm))
  have hm := integral_mono (square_integrable hg hg') (hi'.const_mul _) he
  rw [integral_const_mul,integral_convolution L hv hu] at hm
  rw [pow_two,mul_assoc]
  exact hm

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem average_norm (hn : ∀ t, 0 ≤ w t) (f : E → F) (x : E) :
    ‖average μ w f x‖ ≤ ∫ t, w t * ‖f (x-t)‖ ∂μ := by
  rw [average_apply]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hn _)]

theorem young (hw : Continuous w) (hc : HasCompactSupport w) (hn : ∀ t, 0 ≤ w t)
    (hi : ∫ t, w t ∂μ = 1) (hf : Continuous f) (hf' : HasCompactSupport f) :
    square μ (average μ w f) ≤ square μ f := by
  have he : Continuous (average μ w f) := hf'.continuous_convolution_right _
    (hw.integrable_of_hasCompactSupport hc).locallyIntegrable hf
  have hg : HasCompactSupport (average μ w f) := hc.convolution _ hf'
  simpa only [hi,one_pow,one_mul] using
    dominated hw hc hn (zero_lt_one.trans_eq hi.symm) hf hf' he hg (average_norm hn f)

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
