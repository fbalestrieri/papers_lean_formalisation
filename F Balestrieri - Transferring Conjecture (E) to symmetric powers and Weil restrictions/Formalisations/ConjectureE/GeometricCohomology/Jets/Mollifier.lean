import ConjectureE.GeometricCohomology.Jets.FriedrichsKernel

/-! # Normalized mollifiers with uniformly bounded first moments -/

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

def scale (w : E → ℝ) (r : ℝ) (x : E) : ℝ :=
  (r⁻¹ ^ Module.finrank ℝ E) * w (r⁻¹ • x)

variable {r : ℝ} {w : E → ℝ}

theorem scale_integral (hr : 0 < r) (μ : Measure E) [μ.IsAddHaarMeasure] (w : E → ℝ) :
    ∫ t, scale w r t ∂μ = ∫ t, w t ∂μ := by
  unfold scale
  rw [integral_const_mul,μ.integral_comp_smul_of_nonneg w _ (hR := by positivity),
    smul_eq_mul,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Test.scale (hw : Test w) (hr : 0 < r) : Test (Smoothing.scale w r) := by
  constructor
  · exact contDiff_const.mul (hw.smooth.comp (contDiff_const.smul contDiff_id))
  exact (hw.compact.comp_homeomorph (Homeomorph.smulOfNeZero r⁻¹ (by positivity))).mul_left
    (f := fun _ => r⁻¹ ^ Module.finrank ℝ E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weight_scale (hw : Test w) (hr : 0 < r) : weight (scale w r) = scale (weight w) r := by
  funext t
  have he : fderiv ℝ (scale w r) t = (r⁻¹ ^ Module.finrank ℝ E) •
      r⁻¹ • fderiv ℝ w (r⁻¹ • t) := by
    have hd : DifferentiableAt ℝ (fun x => w (r⁻¹ • x)) t :=
      (hw.diff _).comp t (differentiableAt_id.const_smul r⁻¹)
    exact (fderiv_const_smul hd (r⁻¹ ^ Module.finrank ℝ E)).trans
      (congrArg ((r⁻¹ ^ Module.finrank ℝ E) • ·) (fderiv_comp_smul r⁻¹))
  rw [weight,he]
  simp only [scale,weight,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
    abs_of_pos (pow_pos (inv_pos.mpr hr) _)]
  ring

def bump (E : Type) [NormedAddCommGroup E] : ContDiffBump (0 : E) :=
  ⟨1/2,1,by norm_num,by norm_num⟩

def kernel (μ : Measure E) (r : ℝ) : E → ℝ := scale ((bump E).normed μ) r

theorem bump_test (μ : Measure E) [μ.IsAddHaarMeasure] : Test ((bump E).normed μ) :=
  ⟨(bump E).contDiff_normed,(bump E).hasCompactSupport_normed⟩

theorem kernel_test (μ : Measure E) [μ.IsAddHaarMeasure] (hr : 0 < r) : Test (kernel μ r) := (bump_test μ).scale hr

theorem kernel_integral (μ : Measure E) [μ.IsAddHaarMeasure] (hr : 0 < r) :
    ∫ t, kernel μ r t ∂μ = 1 :=
  (scale_integral hr μ _).trans (bump E).integral_normed

omit [BorelSpace E] in
theorem kernel_nonneg (μ : Measure E) (hr : 0 < r) (t : E) : 0 ≤ kernel μ r t :=
  mul_nonneg (by positivity) ((bump E).nonneg_normed _)

theorem kernel_support (μ : Measure E) [μ.IsAddHaarMeasure] (hr : 0 < r) :
    Function.support (kernel μ r) ⊆ ball 0 r := by
  intro t ht
  have h : r⁻¹ • t ∈ Function.support ((bump E).normed μ) := by
    intro he
    exact ht (by rw [kernel,scale,he,mul_zero])
  rw [ContDiffBump.support_normed_eq,mem_ball,dist_zero_right,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)] at h
  rw [mem_ball,dist_zero_right]
  simpa only [bump,mul_one] using (inv_mul_lt_iff₀ hr).mp h

def moment (μ : Measure E) := ∫ t, weight ((bump E).normed μ) t ∂μ

theorem moment_eq (μ : Measure E) [μ.IsAddHaarMeasure] (hr : 0 < r) :
    ∫ t, weight (kernel μ r) t ∂μ = moment μ := by
  rw [kernel,weight_scale (bump_test μ) hr,scale_integral hr,moment]

theorem moment_pos (μ : Measure E) [μ.IsAddHaarMeasure] : 0 < moment μ := by
  have ht := bump_test μ
  have he : Integrable (weight ((bump E).normed μ)) μ :=
    (weight_cont ht).integrable_of_hasCompactSupport (weight_compact ht)
  have hi : Integrable ((bump E).normed μ) μ := ht.cont.integrable_of_hasCompactSupport ht.compact
  have h := integral_mono hi he (fun x =>
    le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  rw [ContDiffBump.integral_normed] at h
  exact zero_lt_one.trans_le h

/-- The derivative of the commutator with multiplication is bounded
on the square-integrable norm, independently of the smoothing radius. -/
theorem uniform_error [CompleteSpace F] [CompleteSpace G]
    (μ : Measure E) [μ.IsAddHaarMeasure] {A : E → F →L[ℝ] G} (hA : Test A) :
    ∃ B : ℝ, 0 < B ∧ ∀ (f : E → F), Test f → ∀ r : ℝ, 0 < r →
      square μ (error μ (kernel μ r) A f) ≤ B * square μ f := by
  obtain ⟨C,hC,h⟩ := hA.der.bound
  refine ⟨(C * moment μ)^2,pow_pos (mul_pos hC (moment_pos μ)) _,?_⟩
  intro f hf r hr
  rw [← moment_eq μ hr]
  exact error_square (kernel_test μ hr) hA hf (kernel_nonneg μ hr) hC h
    ((moment_pos μ).trans_eq (moment_eq μ hr).symm)

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
