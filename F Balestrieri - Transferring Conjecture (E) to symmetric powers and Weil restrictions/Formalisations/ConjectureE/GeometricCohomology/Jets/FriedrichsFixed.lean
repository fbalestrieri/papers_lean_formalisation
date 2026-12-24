import ConjectureE.GeometricCohomology.Jets.SquareApproximation

/-! # Commutator convergence on smooth compactly supported forms -/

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

variable {f g : E → F} {A : E → F →L[ℝ] G}

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] in
theorem square_sum {U : Type} [NormedAddCommGroup U] {g : E → U} {x : E → G} {C D : ℝ} (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (hg' : HasCompactSupport g)
    (h : ∀ t, ‖x t‖ ≤ C * ‖f t‖ + D * ‖g t‖) :
    square μ x ≤ 2*C^2 * square μ f + 2*D^2 * square μ g := by
  unfold square
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((square_integrable hf hf').const_mul _)
      ((square_integrable hg hg').const_mul _)]
  apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => sq_nonneg _))
    (((square_integrable hf hf').const_mul _).add ((square_integrable hg hg').const_mul _))
  filter_upwards with t
  exact (pow_le_pow_left₀ (norm_nonneg _) (h t) 2).trans
    (by simp only [Pi.add_apply]; nlinarith only [sq_nonneg (C * ‖f t‖ - D * ‖g t‖)])

omit [FiniteDimensional ℝ E] in
theorem derivative_bound (hf : Test f) (hA : Test A)
    {C D : ℝ} (hC : ∀ t, ‖A t‖ ≤ C) (hD : ∀ t, ‖fderiv ℝ A t‖ ≤ D) :
    square μ (fderiv ℝ (fun x => A x (f x))) ≤
      2*C^2 * square μ (fderiv ℝ f) + 2*D^2 * square μ f := by
  apply square_sum hf.der.cont hf.der.compact hf.cont hf.compact
  intro t
  rw [fderiv_clm_apply (hA.diff t) (hf.diff t)]
  refine (norm_add_le _ _).trans (add_le_add
    (((A t).opNorm_comp_le (fderiv ℝ f t)).trans
      (mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _))) ?_)
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg ((norm_nonneg (fderiv ℝ A t)).trans (hD t)) (norm_nonneg _)) (fun v => ?_)
  exact ((fderiv ℝ A t v).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right (((fderiv ℝ A t).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hD t) (norm_nonneg _))) (norm_nonneg _)).trans_eq
      (mul_right_comm _ _ _))

theorem error_fixed [CompleteSpace F] [CompleteSpace G]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hf : Test f) (hA : Test A) :
    Tendsto (fun r : ℝ => square μ (error μ (kernel μ r) A f)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := hA.bound
  obtain ⟨D,_,hD⟩ := hA.der.bound
  let d := fderiv ℝ (fun t => A t (f t))
  have hd : Test d := (hf.action hA.smooth).der
  let a (r : ℝ) := average μ (kernel μ r) f - f
  let b (r : ℝ) := average μ (kernel μ r) d - d
  have he : Tendsto (fun r : ℝ => 2 * (2*C^2 * square μ
        (average μ (kernel μ r) (fderiv ℝ f) - fderiv ℝ f) + 2*D^2 * square μ (a r)) +
        2 * square μ (b r)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,add_zero] using
      ((((hf.der.approximate μ).const_mul (2*C^2)).add
        ((hf.approximate μ).const_mul (2*D^2))).const_mul 2).add
          ((hd.approximate μ).const_mul 2)
  refine squeeze_zero' (Eventually.of_forall fun _ => square_nonneg _ _) ?_ he
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hw := kernel_test μ (show 0 < r from hr)
  have ha : Test (a r) := (hw.avg hf).sub hf
  have hb : Test (b r) := (hw.avg hd).sub hd
  have h₁ : fderiv ℝ (a r) = average μ (kernel μ r) (fderiv ℝ f) - fderiv ℝ f := by
    funext x
    unfold a
    rw [fderiv_sub ((hw.avg hf).diff x) (hf.diff x),hw.der_right hf]
    rfl
  have h₂ : error μ (kernel μ r) A f =
      fderiv ℝ (fun t => A t (a r t)) - b r := by
    have hg : (fun t => A t (a r t)) =
        (fun t => A t (average μ (kernel μ r) f t)) - (fun t => A t (f t)) := by
      funext t
      exact map_sub _ _ _
    rw [hg]
    funext t
    rw [Pi.sub_apply,fderiv_sub (((hw.avg hf).action hA.smooth).diff t)
      ((hf.action hA.smooth).diff t)]
    unfold b d error
    rw [hw.der_right (hf.action hA.smooth)]
    simp only [Pi.sub_apply]
    abel
  rw [h₂,← h₁]
  exact (square_sub (ha.action hA.smooth).der.cont (ha.action hA.smooth).der.compact
    hb.cont hb.compact).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (derivative_bound ha hA hC hD) (by norm_num)) _)

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
