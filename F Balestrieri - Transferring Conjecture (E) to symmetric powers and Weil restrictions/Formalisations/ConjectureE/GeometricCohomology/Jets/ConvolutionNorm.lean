import ConjectureE.GeometricCohomology.Jets.Friedrichs

/-! # Pointwise bounds for smoothing kernels and their derivatives -/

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

variable {f : E → F} {w : E → ℝ} {ι : Type} {l : Filter ι} {u : ι → E → F}

omit [FiniteDimensional ℝ E] in
theorem CauchySquare.bounded [l.NeBot] (h : CauchySquare μ l u) (hu : ∀ i, Test (u i)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in l, square μ (u i) ≤ B := by
  obtain ⟨i,hi⟩ := (h 1 one_pos).exists
  refine ⟨2 * square μ (u i) + 2,by linarith [square_nonneg μ (u i)],?_⟩
  filter_upwards [hi] with j hj
  have hd := (hu i).sub (hu j)
  have he := square_sub (μ := μ) (hu i).cont (hu i).compact hd.cont hd.compact
  rw [sub_sub_cancel] at he
  linarith

theorem norm_integral_bound {g : E → G} {h : E → F} (hg : Test g) (hf : Test f)
    (x : E) {c : ℝ} (hc : 0 ≤ c) (hb : ∀ t, ‖h t‖ ≤ ‖g t‖ * c * ‖f (x-t)‖) :
    ‖∫ t, h t ∂μ‖ ≤ (square μ g + square μ f) * c := by
  have hi := square_integrable (μ := μ) hg.cont hg.compact
  have hj := (square_integrable (μ := μ) hf.cont hf.compact).comp_sub_left x
  unfold square
  rw [← integral_sub_left_eq_self (fun t => ‖f t‖^2) μ x,← integral_add hi hj,← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => norm_nonneg _) ((hi.add hj).mul_const c) ?_)
  filter_upwards with t
  refine (hb t).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [sq_nonneg (‖g t‖- ‖f (x-t)‖),sq_nonneg (‖g t‖+‖f (x-t)‖)]) hc

theorem Test.pointwise (hw : Test w) (hf : Test f) (x : E) :
    ‖average μ w f x‖ ≤ square μ w + square μ f := by
  rw [average_apply,← mul_one (square μ w + square μ f)]
  exact norm_integral_bound hw hf x zero_le_one fun t => by rw [norm_smul,mul_one]

theorem Test.der_bound (hw : Test w) (hf : Test f) (x : E) :
    ‖fderiv ℝ (average μ w f) x‖ ≤ square μ (fderiv ℝ w) + square μ f := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (square_nonneg _ _) (square_nonneg _ _))
  intro v
  rw [hw.der_left hf]
  apply norm_integral_bound hw.der hf x (norm_nonneg v)
  intro t
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right ((fderiv ℝ w t).le_opNorm v) (norm_nonneg _)

/-- The order-one differential operator with constant coefficients `L`. -/
def linearDer (L : (E →L[ℝ] F) →L[ℝ] G) (f : E → F) := fun x => L (fderiv ℝ f x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Test.lin_der (hf : Test f) (L : (E →L[ℝ] F) →L[ℝ] G) :
    Test (linearDer L f) := hf.der.action contDiff_const

theorem Test.average_der [CompleteSpace F] [CompleteSpace G] (hw : Test w) (hf : Test f)
    (L : (E →L[ℝ] F) →L[ℝ] G) :
    average μ w (linearDer L f) = linearDer L (average μ w f) := by
  funext x
  change _ = L (fderiv ℝ (average μ w f) x)
  rw [hw.der_right hf,hw.linear hf.der]
  rfl

theorem Test.average_residual [CompleteSpace F] [CompleteSpace G]
    (hw : Test w) (hf : Test f) {g : E → G} (hg : Test g)
    (L : (E →L[ℝ] F) →L[ℝ] G) (x : E) :
    ‖average μ w (linearDer L f - g) x‖ ≤
      ‖L‖ * (square μ (fderiv ℝ w) + square μ f) + (square μ w + square μ g) := by
  rw [hw.average_sub (hf.lin_der L) hg,hw.average_der hf,Pi.sub_apply]
  exact (norm_sub_le _ _).trans (add_le_add
    ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hw.der_bound hf x) (norm_nonneg _)))
    (hw.pointwise hg x))

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
