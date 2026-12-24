import ConjectureE.GeometricCohomology.Jets.Young

/-! # Differentiating a smoothing operator in two ways -/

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

structure Test (f : E → F) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

variable {w : E → ℝ} {f g : E → F} {A : E → F →L[ℝ] G}

namespace Test

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cont (h : Test f) : Continuous f := h.smooth.continuous

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem diff (h : Test f) : Differentiable ℝ f := h.smooth.differentiable (by simp)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem der (h : Test f) : Test (fderiv ℝ f) :=
  ⟨h.smooth.fderiv_right (by simp),h.compact.fderiv ℝ⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sub (hf : Test f) (hg : Test g) : Test (f-g) :=
  ⟨hf.smooth.sub hg.smooth,hf.compact.sub hg.compact⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem action (hf : Test f) (hA : ContDiff ℝ ∞ A) :
    Test (fun x => A x (f x)) := by
  refine ⟨hA.clm_apply hf.smooth,?_⟩
  apply hf.compact.mono
  intro x hx h
  exact hx (by simp [h])

theorem avg (hw : Test w) (hf : Test f) : Test (average μ w f) :=
  ⟨hf.compact.contDiff_convolution_right _ hw.cont.locallyIntegrable hf.smooth,
    hw.compact.convolution _ hf.compact⟩

theorem der_right (hw : Test w) (hf : Test f) :
    fderiv ℝ (average μ w f) = average μ w (fderiv ℝ f) := by
  funext x
  exact (hf.compact.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    hw.cont.locallyIntegrable (hf.smooth.of_le (by simp)) x).fderiv

theorem der_left (hw : Test w) (hf : Test f) (x v : E) :
    fderiv ℝ (average μ w f) x v =
      ∫ t, (fderiv ℝ w t v) • f (x-t) ∂μ := by
  let L : (E →L[ℝ] ℝ) →L[ℝ] F →L[ℝ] E →L[ℝ] F :=
    ContinuousLinearMap.precompL E (ContinuousLinearMap.lsmul ℝ ℝ)
  have he : fderiv ℝ (average μ w f) x = (fderiv ℝ w ⋆[L,μ] f) x :=
    (hw.compact.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (hw.smooth.of_le (by simp)) hf.cont.locallyIntegrable x).fderiv
  rw [he,convolution_def]
  exact ContinuousLinearMap.integral_apply
    (hf.compact.convolutionExists_right L hw.der.cont.locallyIntegrable hf.cont x) _

omit [FiniteDimensional ℝ E] in
theorem integral_der_left (hw : Test w) (hf : Test f) (x v : E) :
    Integrable (fun t => (fderiv ℝ w t v) • f (x-t)) μ := by
  have hc : Continuous (fun t => fderiv ℝ w t v) := hw.der.cont.clm_apply continuous_const
  have hs : HasCompactSupport (fun t => fderiv ℝ w t v) :=
    hw.der.compact.comp_left (g := fun a : E →L[ℝ] ℝ => a v) rfl
  exact (hc.smul (hf.cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    (hs.smul_right (f' := fun t => f (x-t)))

theorem linear [CompleteSpace F] [CompleteSpace G] (hw : Test w) (hf : Test f)
    (L : F →L[ℝ] G) (x : E) :
    L (average μ w f x) = average μ w (fun y => L (f y)) x := by
  rw [average_apply,average_apply,← L.integral_comp_comm
    (show Integrable (fun t => w t • f (x-t)) μ from
      hf.compact.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) (μ := μ) hw.cont.locallyIntegrable hf.cont x)]
  simp only [map_smul]

theorem average_sub (hw : Test w) (hf : Test f) (hg : Test g) :
    average μ w (f-g) = average μ w f - average μ w g := by
  funext x
  rw [Pi.sub_apply,average_apply,average_apply,average_apply]
  simp only [Pi.sub_apply,smul_sub]
  exact integral_sub
    (hf.compact.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (μ := μ) hw.cont.locallyIntegrable hf.cont x)
    (hg.compact.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (μ := μ) hw.cont.locallyIntegrable hg.cont x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem bound (hf : Test f) : ∃ C : ℝ, 0 < C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C,h⟩ := hf.compact.exists_bound_of_continuous hf.cont
  exact ⟨max C 1,lt_max_of_lt_right zero_lt_one,fun x => (h x).trans (le_max_left _ _)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem oscillation (hf : Test f) {C : ℝ} (h : ∀ x, ‖fderiv ℝ f x‖ ≤ C) (x y : E) :
    ‖f x - f (x-y)‖ ≤ C * ‖y‖ := by
  have he := (convex_univ (𝕜 := ℝ) (E := E)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.diff z) (fun z _ => h z) (mem_univ (x-y)) (mem_univ x)
  rwa [sub_sub_cancel] at he

end Test

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
