import ConjectureE.GeometricCohomology.Jets.ConvolutionNorm

/-! # Converting weak equations into square-integrable limits under smoothing -/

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

variable {ι : Type} {l : Filter ι} {u : ι → E → F} {v : ι → E → G}
    {S : Set E} {w : E → ℝ} {f : E → F} {g : E → G}

def WeakZero (μ : Measure E) (l : Filter ι) (u : ι → E → F) : Prop :=
  ∀ φ : E → ℝ, Test φ → Tendsto (fun i => ∫ t, φ t • u i t ∂μ) l (𝓝 0)

theorem WeakZero.point (h : WeakZero μ l u) (hw : Test w) (x : E) :
    Tendsto (fun i => average μ w (u i) x) l (𝓝 0) := by
  have ht : Test (fun t => w (x-t)) := ⟨hw.smooth.comp (contDiff_const.sub contDiff_id),
    hw.compact.comp_homeomorph (Homeomorph.subLeft x)⟩
  apply (h _ ht).congr
  intro i
  rw [average_apply,← integral_sub_left_eq_self (fun t => w (x-t) • u i t) μ x]
  simp only [sub_sub_cancel]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem bounded_convergence [l.IsCountablyGenerated] (h : ∀ x, Tendsto (fun i => u i x) l (𝓝 0))
    (hu : ∀ i, Continuous (u i)) (hs : IsCompact S) (hu' : ∀ i, Function.support (u i) ⊆ S)
    {C : ℝ} (hb : ∀ᶠ i in l, ∀ x, ‖u i x‖ ≤ C) :
    Tendsto (fun i => square μ (u i)) l (𝓝 0) := by
  have he : (∫ _ : E, (0:ℝ) ∂μ) = 0 := by simp
  rw [← he]
  refine tendsto_integral_filter_of_dominated_convergence (S.indicator (fun _ => C^2))
    (Eventually.of_forall fun i => ((hu i).norm.pow 2).aestronglyMeasurable) ?_
    ((integrable_indicator_iff hs.measurableSet).mpr (integrableOn_const hs.measure_lt_top.ne)) ?_
  · filter_upwards [hb] with i hi
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact pow_le_pow_left₀ (norm_nonneg _) (hi x) 2
    rw [indicator_of_notMem hx,show u i x = 0 from not_not.mp (fun h => hx (hu' i h))]
    simp
  filter_upwards with x
  simpa only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] using (h x).norm.pow 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem residual_support (L : (E →L[ℝ] F) →L[ℝ] G) (hf : tsupport f ⊆ S)
    (hg : tsupport g ⊆ S) : Function.support (linearDer L f - g) ⊆ S := by
  intro x hx
  by_contra hn
  have h₁ : fderiv ℝ f x = 0 := not_not.mp fun h =>
    hn (hf (tsupport_fderiv_subset ℝ (subset_tsupport _ h)))
  have h₂ : g x = 0 := not_not.mp fun h => hn (hg (subset_tsupport _ h))
  exact hx (by simp [linearDer,h₁,h₂])

/-- Weak convergence against test functions suffices after convolution
at a fixed scale. Uniform domination uses the square norms of the inputs
of the differential operator, with no bound on their derivatives. -/
theorem weak_convolution [CompleteSpace F] [CompleteSpace G] [l.NeBot]
    [l.IsCountablyGenerated] (L : (E →L[ℝ] F) →L[ℝ] G) (hw : Test w)
    (hu : ∀ i, Test (u i)) (hv : ∀ i, Test (v i))
    (hcu : CauchySquare μ l u) (hcv : CauchySquare μ l v)
    (hs : IsCompact S) (hu' : ∀ i, tsupport (u i) ⊆ S) (hv' : ∀ i, tsupport (v i) ⊆ S)
    (h : WeakZero μ l (fun i => linearDer L (u i) - v i)) :
    Tendsto (fun i => square μ (average μ w (linearDer L (u i) - v i))) l (𝓝 0) := by
  obtain ⟨B,_,hB⟩ := hcu.bounded hu
  obtain ⟨C,_,hC⟩ := hcv.bounded hv
  refine bounded_convergence (h.point hw) (fun i =>
    (hw.avg (((hu i).lin_der L).sub (hv i))).cont)
    (IsCompact.add hw.compact hs) (fun i =>
      (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)).trans
        (Set.add_subset_add (subset_tsupport _) (residual_support L (hu' i) (hv' i))))
    (C := ‖L‖ * (square μ (fderiv ℝ w) + B) + (square μ w + C)) ?_
  filter_upwards [hB,hC] with i hi hj
  intro x
  exact (hw.average_residual (hu i) (hv i) L x).trans
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right hi _) (norm_nonneg L))
      (add_le_add_right hj _))

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
