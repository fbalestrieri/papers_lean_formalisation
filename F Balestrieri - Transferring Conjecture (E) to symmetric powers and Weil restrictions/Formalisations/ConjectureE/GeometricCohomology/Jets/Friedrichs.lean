import ConjectureE.GeometricCohomology.Jets.FriedrichsFixed

/-! # Friedrichs commutator lemma in iterated square-integrable limits -/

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

variable {ι : Type} {l : Filter ι} {u : ι → E → F}

/-- First pass to a limit in the original sequence at fixed radius, then
shrink the radius. -/
abbrev iter (l : Filter ι) := (𝓝[>] (0:ℝ)).curry l

def CauchySquare (μ : Measure E) (l : Filter ι) (u : ι → E → F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ᶠ j in l, square μ (u i-u j) < ε

omit [FiniteDimensional ℝ E] in
theorem CauchySquare.transfer [l.NeBot] (hc : CauchySquare μ l u) (hu : ∀ i, Test (u i))
    (T : ℝ → (E → F) → (E → G)) (h : ∀ r > 0, ∀ f, Test f → Test (T r f))
    (hsub : ∀ r > 0, ∀ f g, Test f → Test g → T r (f-g) = T r f - T r g)
    {B : ℝ} (hB : 0 < B) (hb : ∀ f, Test f → ∀ r > 0, square μ (T r f) ≤ B * square μ f)
    (hs : ∀ f, Test f → Tendsto (fun r => square μ (T r f)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun z : ℝ × ι => square μ (T z.1 (u z.2))) (iter l) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨i,hi⟩ := (hc (ε / (4*B)) (by positivity)).exists
  rw [eventually_curry_iff]
  filter_upwards [self_mem_nhdsWithin,
    (hs _ (hu i)).eventually (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity))] with r hr hs'
  filter_upwards [hi] with j hj
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (square_nonneg _ _)]
  have he : T r (u j) = T r (u i) - T r (u i - u j) := by
    rw [hsub r hr _ _ (hu i) (hu j),sub_sub_cancel]
  rw [he]
  have h₁ := h r hr _ (hu i)
  have h₂ := h r hr _ ((hu i).sub (hu j))
  refine (square_sub h₁.cont h₁.compact h₂.cont h₂.compact).trans_lt ?_
  have h₃ := hb _ ((hu i).sub (hu j)) r hr
  have h₄ := (lt_div_iff₀ (show 0 < 4*B by positivity)).mp hj
  change square μ (T r (u i)) < ε / 4 at hs'
  linarith

theorem CauchySquare.friedrichs [l.NeBot] [CompleteSpace F] [CompleteSpace G]
    (hc : CauchySquare μ l u) (hu : ∀ i, Test (u i)) {A : E → F →L[ℝ] G} (hA : Test A) :
    Tendsto (fun z : ℝ × ι => square μ (error μ (kernel μ z.1) A (u z.2))) (iter l) (𝓝 0) := by
  obtain ⟨_,hB,hb⟩ := uniform_error μ hA
  exact hc.transfer hu (fun r => error μ (kernel μ r) A)
    (fun _ hr _ hf => error_test (kernel_test μ hr) hA hf)
    (fun _ hr _ _ hf hg => error_sub (kernel_test μ hr) hA hf hg)
    hB hb (fun _ hf => error_fixed μ hf hA)

theorem CauchySquare.smooth [l.NeBot] [CompleteSpace F]
    (hc : CauchySquare μ l u) (hu : ∀ i, Test (u i)) :
    Tendsto (fun z : ℝ × ι => square μ (average μ (kernel μ z.1) (u z.2) - u z.2))
      (iter l) (𝓝 0) := by
  refine hc.transfer hu (fun r f => average μ (kernel μ r) f - f)
    (fun _ hr _ hf => ((kernel_test μ hr).avg hf).sub hf)
    (fun r hr f g hf hg => ?_) (show (0:ℝ) < 4 by norm_num) (fun f hf r hr => ?_)
    (fun _ hf => hf.approximate μ)
  · dsimp only
    rw [(kernel_test μ hr).average_sub hf hg]
    abel
  have hw := kernel_test μ hr
  have ha := young hw.cont hw.compact (kernel_nonneg μ hr) (kernel_integral μ hr)
    hf.cont hf.compact
  refine (square_sub (hw.avg hf).cont (hw.avg hf).compact hf.cont hf.compact).trans ?_
  linarith

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
