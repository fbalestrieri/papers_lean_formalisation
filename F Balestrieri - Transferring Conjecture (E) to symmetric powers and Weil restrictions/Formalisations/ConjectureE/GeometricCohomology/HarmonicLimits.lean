import ConjectureE.GeometricCohomology.HarmonicEstimates

/-! # Global uniform convergence of fixed-scale regularizations -/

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

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [NormedSpace ℝ F] in
theorem uniform_limit [CompleteSpace F] [l.NeBot]
    (h : ∀ ε > 0, ∃ i, ∀ᶠ j in l, ∀ x, dist (u i x) (u j x) < ε) :
    ∃ g, TendstoUniformly u g l := by
  have hc (x : E) : Cauchy (l.map fun i => u i x) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε he => ?_⟩
    obtain ⟨i,hi⟩ := h (ε/2) (by positivity)
    refine ⟨ball (u i x) (ε/2),?_,fun a ha b hb => ?_⟩
    · exact mem_map.mpr (hi.mono fun j hj => mem_ball.mpr ((dist_comm ..).trans_lt (hj x)))
    exact (dist_triangle _ (u i x) _).trans_lt (by
      rw [dist_comm (u i x)]
      exact (add_lt_add (mem_ball.mp ha) (mem_ball.mp hb)).trans_eq (add_halves ε))
  choose g hg using fun x => cauchy_iff_exists_le_nhds.mp (hc x)
  refine ⟨g,Metric.tendstoUniformly_iff.mpr fun ε he => ?_⟩
  obtain ⟨i,hi⟩ := h (ε/2) (by positivity)
  filter_upwards [hi] with j hj
  intro x
  have ht : Tendsto (fun j => u j x) l (𝓝 (g x)) := hg x
  have hv : dist (g x) (u i x) ≤ ε/2 :=
    le_of_tendsto (ht.dist tendsto_const_nhds) (hi.mono fun j h =>
      (dist_comm ..).trans_le (h x).le)
  exact (dist_triangle _ (u i x) _).trans_lt
    ((add_lt_add_of_le_of_lt hv (hj x)).trans_eq (add_halves ε))

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem linear_limit [CompleteSpace G] [l.NeBot]
    (hu : ∀ i, Test (u i)) (hc : CauchySquare μ l u) (T : (E → F) → E → G)
    (hT : ∀ f, Test f → ∀ c : ℝ, T (c • f) = c • T f)
    (hS : ∀ f g, Test f → Test g → T (f-g) = T f - T g)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ f, Test f → ∀ x, ‖T f x‖ ≤ B + square μ f) :
    ∃ g, TendstoUniformly (fun i => T (u i)) g l := by
  apply uniform_limit
  intro ε he
  obtain ⟨δ,hd,h⟩ := uniform_bound μ T hT hB hb he
  obtain ⟨i,hi⟩ := (hc δ hd).exists
  refine ⟨i,hi.mono fun j hj x => ?_⟩
  have ha := h _ ((hu i).sub (hu j)) hj x
  rwa [hS _ _ (hu i) (hu j),Pi.sub_apply,← dist_eq_norm] at ha

theorem smooth_limit [CompleteSpace F] [l.NeBot]
    (hu : ∀ i, Test (u i)) (hc : CauchySquare μ l u) (hw : Test w) :
    ∃ f, TendstoUniformly (fun i => average μ w (u i)) f l ∧
      TendstoUniformly (fun i => fderiv ℝ (average μ w (u i))) (fderiv ℝ f) l ∧
      Differentiable ℝ f := by
  obtain ⟨g,hg⟩ := linear_limit hu hc (average μ w) (fun f _ c => average_smul μ w f c)
    (fun _ _ hf hh => hw.average_sub hf hh)
    (square_nonneg μ w) (fun _ hf => hw.pointwise hf)
  obtain ⟨g',hg'⟩ := linear_limit hu hc (fun f => fderiv ℝ (average μ w f))
    (fun f hf c => by
      dsimp only
      rw [average_smul]
      funext x
      exact fderiv_const_smul ((hw.avg hf).diff x) c)
    (fun _ _ hf hh => by
      dsimp only
      rw [hw.average_sub hf hh]
      funext x
      exact fderiv_sub ((hw.avg hf).diff x) ((hw.avg hh).diff x))
    (square_nonneg μ (fderiv ℝ w)) (fun _ hf => hw.der_bound hf)
  have he (x : E) := hasFDerivAt_of_tendstoUniformly hg'
    (fun i x => ((hw.avg (hu i)).diff x).hasFDerivAt) hg.tendsto_at x
  exact ⟨g,hg,(show fderiv ℝ g = g' from funext fun x => (he x).fderiv).symm ▸ hg',
    fun x => (he x).differentiableAt⟩

end Regularity
end Jet.Smoothing

end
end ConjectureE.GeometricCohomology
