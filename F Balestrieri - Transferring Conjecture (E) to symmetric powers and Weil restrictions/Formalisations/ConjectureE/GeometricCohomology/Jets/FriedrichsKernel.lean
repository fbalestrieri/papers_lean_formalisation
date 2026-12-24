import ConjectureE.GeometricCohomology.Jets.SmoothConvolution

/-! # Friedrichs commutator estimate for a variable coefficient -/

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

/-- Multiplication by a varying coefficient matrix commutes with
smoothing up to a first derivative error bounded in the original norm. -/
def error (μ : Measure E) (w : E → ℝ) (A : E → F →L[ℝ] G) (f : E → F) :
    E → E →L[ℝ] G :=
  fderiv ℝ (fun x => A x (average μ w f x)) -
    fderiv ℝ (average μ w (fun x => A x (f x)))

def weight (w : E → ℝ) (y : E) := w y + ‖fderiv ℝ w y‖ * ‖y‖

variable {w : E → ℝ} {f g : E → F} {A : E → F →L[ℝ] G}
    {C : ℝ} (hw : Test w) (hA : Test A) (hf : Test f)
    (hn : ∀ t, 0 ≤ w t) (hC : 0 < C) (h : ∀ x, ‖fderiv ℝ A x‖ ≤ C)

include hw in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weight_cont : Continuous (weight w) :=
  hw.cont.add (hw.der.cont.norm.mul continuous_id.norm)

include hw in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weight_compact : HasCompactSupport (weight w) :=
  hw.compact.add (hw.der.compact.norm.mul_right (f' := fun t => ‖t‖))

include hn in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem weight_nonneg (t : E) : 0 ≤ weight w t :=
  add_nonneg (hn t) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

include hw hA hf in
theorem error_test : Test (error μ w A f) :=
  ((hw.avg hf).action hA.smooth).der.sub (hw.avg (hf.action hA.smooth)).der

include hw hA hf in
theorem error_sub (hg : Test g) : error μ w A (f-g) = error μ w A f - error μ w A g := by
  have he : (fun x => A x ((f-g) x)) = (fun x => A x (f x)) - (fun x => A x (g x)) := by
    funext x
    exact map_sub _ _ _
  have hi : (fun x => A x (average μ w (f-g) x)) =
      (fun x => A x (average μ w f x)) - (fun x => A x (average μ w g x)) := by
    rw [hw.average_sub hf hg]
    funext x
    exact map_sub _ _ _
  funext x
  unfold error
  rw [hi,he,hw.average_sub (hf.action hA.smooth) (hg.action hA.smooth)]
  simp only [Pi.sub_apply]
  rw [fderiv_sub (((hw.avg hf).action hA.smooth).diff x)
      (((hw.avg hg).action hA.smooth).diff x),
    fderiv_sub ((hw.avg (hf.action hA.smooth)).diff x)
      ((hw.avg (hg.action hA.smooth)).diff x)]
  abel

variable [CompleteSpace F] [CompleteSpace G]

def integrand (w : E → ℝ) (A : E → F →L[ℝ] G) (f : E → F) (x v t : E) : G :=
  fderiv ℝ w t v • ((A x - A (x-t)) (f (x-t))) +
    w t • (fderiv ℝ A x v (f (x-t)))

include hw hA hf in
omit [CompleteSpace F] [CompleteSpace G] [FiniteDimensional ℝ E] in
theorem integrable (x v : E) : Integrable (integrand w A f x v) μ := by
  let L : E → F →L[ℝ] G := fun t => A x - A (x-t)
  have hc : Continuous L := continuous_const.sub (hA.cont.comp (continuous_const.sub continuous_id))
  have hg : Continuous (fun t => f (x-t)) := hf.cont.comp (continuous_const.sub continuous_id)
  have hD : Continuous (fun t => fderiv ℝ w t v) := hw.der.cont.clm_apply continuous_const
  have hs : HasCompactSupport (fun t => fderiv ℝ w t v) :=
    hw.der.compact.comp_left (g := fun a : E →L[ℝ] ℝ => a v) rfl
  exact ((hD.smul (hc.clm_apply hg)).integrable_of_hasCompactSupport
    (hs.smul_right (f' := fun t => L t (f (x-t))))).add
      ((hw.cont.smul ((fderiv ℝ A x v).continuous.comp hg)).integrable_of_hasCompactSupport
        (hw.compact.smul_right (f' := fun t => fderiv ℝ A x v (f (x-t)))))

include hw hA hf in
theorem error_formula (x v : E) : error μ w A f x v = ∫ t, integrand w A f x v t ∂μ := by
  let H := hf.action hA.smooth
  change (fderiv ℝ (fun x => A x (average μ w f x)) x -
    fderiv ℝ (average μ w (fun x => A x (f x))) x) v = _
  rw [fderiv_clm_apply (hA.diff x) ((hw.avg hf).diff x),
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply]
  change A x (fderiv ℝ (average μ w f) x v) + fderiv ℝ A x v (average μ w f x) -
    fderiv ℝ (average μ w (fun x => A x (f x))) x v = _
  have hwf : Integrable (fun t => w t • f (x-t)) μ :=
    hf.compact.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (μ := μ) hw.cont.locallyIntegrable hf.cont x
  have hd := hw.integral_der_left (μ := μ) hf x v
  have ha : Integrable (fun t => A x (fderiv ℝ w t v • f (x-t)) +
      fderiv ℝ A x v (w t • f (x-t))) μ :=
    ((A x).integrable_comp hd).add ((fderiv ℝ A x v).integrable_comp hwf)
  rw [hw.der_left hf,hw.der_left H,average_apply,
    ← (A x).integral_comp_comm hd,← (fderiv ℝ A x v).integral_comp_comm hwf,
    ← integral_add ((A x).integrable_comp hd) ((fderiv ℝ A x v).integrable_comp hwf),
    ← integral_sub ha
      (hw.integral_der_left H x v)]
  apply integral_congr_ae
  filter_upwards with t
  simp only [integrand,map_smul,ContinuousLinearMap.sub_apply,smul_sub]
  abel

include hA hn h in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompleteSpace F] [CompleteSpace G] in
theorem integrand_bound (x v t : E) :
    ‖integrand w A f x v t‖ ≤ C * weight w t * ‖f (x-t)‖ * ‖v‖ := by
  have he := hA.oscillation h x t
  have hb := (A x - A (x-t)).le_opNorm (f (x-t))
  have hd := (fderiv ℝ A x v).le_opNorm (f (x-t))
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs (w t),abs_of_nonneg (hn t)]
  calc
    _ ≤ (‖fderiv ℝ w t‖ * ‖v‖) * (C * ‖t‖ * ‖f (x-t)‖) +
        w t * (C * ‖v‖ * ‖f (x-t)‖) := by
      exact add_le_add
        (mul_le_mul ((fderiv ℝ w t).le_opNorm v)
          (hb.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        (mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_right
          (((fderiv ℝ A x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)))
          (norm_nonneg _))) (hn t))
    _ = _ := by unfold weight; ring

include hw hA hf hn hC h in
theorem bound_error (x : E) :
    ‖error μ w A f x‖ ≤ ∫ t, C * weight w t * ‖f (x-t)‖ ∂μ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg (fun t =>
    mul_nonneg (mul_nonneg hC.le (weight_nonneg hn t)) (norm_nonneg _))) fun v => ?_
  let g (t : E) := C * weight w t * ‖f (x-t)‖
  have hg : Integrable g μ := by
    refine ((continuous_const.mul (weight_cont hw)).mul
      (hf.cont.comp (continuous_const.sub continuous_id)).norm).integrable_of_hasCompactSupport ?_
    exact ((weight_compact hw).mul_left (f := fun _ => C)).mul_right
      (f' := fun t => ‖f (x-t)‖)
  rw [error_formula hw hA hf,← integral_mul_const]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono (integrable hw hA hf x v).norm (hg.mul_const _)
      (fun t => integrand_bound hA hn h x v t))

include hw hA hf hn hC h in
theorem error_square (hi : 0 < ∫ t, weight w t ∂μ) :
    square μ (error μ w A f) ≤ (C * ∫ t, weight w t ∂μ)^2 * square μ f := by
  have he := error_test (μ := μ) hw hA hf
  have hh : 0 < ∫ t, C * weight w t ∂μ := by rw [integral_const_mul]; exact mul_pos hC hi
  have hm := dominated (continuous_const.mul (weight_cont hw))
    ((weight_compact hw).mul_left (f := fun _ => C))
    (fun t => mul_nonneg hC.le (weight_nonneg hn t)) hh hf.cont hf.compact he.cont he.compact
    (bound_error hw hA hf hn hC h)
  simpa only [Pi.mul_apply,integral_const_mul] using hm

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
