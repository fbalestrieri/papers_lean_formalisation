import ConjectureE.GeometricCohomology.Jets.WeakConvolution

/-! # Local estimates for square-norm limits -/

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

variable {ι H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {l : Filter ι} {u : ι → E → F} {v : ι → E → G} {w : ι → E → H}
    {f : E → F} {g : E → G} {A : E → F →L[ℝ] G} {C D : ℝ}

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] in
theorem square_le (hf : Continuous f) (hf' : HasCompactSupport f)
    (h : ∀ t, ‖g t‖ ≤ C * ‖f t‖) : square μ g ≤ C^2 * square μ f := by
  unfold square
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall (fun _ => sq_nonneg _))
    ((square_integrable hf hf').const_mul _) ?_
  filter_upwards with t
  exact (pow_le_pow_left₀ (norm_nonneg _) (h t) 2).trans_eq (mul_pow _ _ _)

omit [FiniteDimensional ℝ E] in
theorem CauchySquare.action (hc : CauchySquare μ l u)
    (hu : ∀ i, Test (u i)) (hA : Test A) :
    CauchySquare μ l (fun i x => A x (u i x)) := by
  obtain ⟨B,hB,h⟩ := hA.bound
  intro ε hε
  filter_upwards [hc (ε/B^2) (by positivity)] with i hi
  filter_upwards [hi] with j hj
  have hb (t : E) : ‖((fun x => A x (u i x))-(fun x => A x (u j x))) t‖ ≤
      B * ‖(u i - u j) t‖ := by
    rw [Pi.sub_apply,← map_sub,Pi.sub_apply]
    exact ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h t) (norm_nonneg _))
  have hd := (hu i).sub (hu j)
  exact (square_le hd.cont hd.compact hb).trans_lt ((lt_div_iff₀' (pow_pos hB _)).mp hj)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ H] in
theorem tendsto_square_sum (h : ∀ᶠ i in l, ∀ x, ‖w i x‖ ≤ C * ‖u i x‖ + D * ‖v i x‖)
    (hu : ∀ᶠ i in l, Test (u i)) (hv : ∀ᶠ i in l, Test (v i))
    (h₁ : Tendsto (fun i => square μ (u i)) l (𝓝 0))
    (h₂ : Tendsto (fun i => square μ (v i)) l (𝓝 0)) :
    Tendsto (fun i => square μ (w i)) l (𝓝 0) := by
  have he := (h₁.const_mul (2*C^2)).add (h₂.const_mul (2*D^2))
  rw [mul_zero,mul_zero,add_zero] at he
  refine squeeze_zero' (Eventually.of_forall (fun i => square_nonneg _ _)) ?_ he
  filter_upwards [h,hu,hv] with i hi hiu hiv
  exact square_sum hiu.cont hiu.compact hiv.cont hiv.compact hi

theorem tendsto_iter {X : Type} [TopologicalSpace X] {f : ℝ × ι → X} {x : X}
    (h : ∀ r > 0, Tendsto (fun i => f (r,i)) l (𝓝 x)) :
    Tendsto f (iter l) (𝓝 x) := by
  apply tendsto_def.mpr
  intro U hU
  rw [mem_curry_iff]
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (h r hr) hU

theorem iter_pos (l : Filter ι) : ∀ᶠ z : ℝ × ι in iter l, 0 < z.1 := by
  rw [eventually_curry_iff]
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact Eventually.of_forall fun _ => hr

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
