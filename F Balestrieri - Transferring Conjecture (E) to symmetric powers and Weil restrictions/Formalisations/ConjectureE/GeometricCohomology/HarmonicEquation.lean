import ConjectureE.GeometricCohomology.HarmonicCutoff
import ConjectureE.GeometricCohomology.HarmonicKernels

/-! # Passing localized first-order equations through a fixed smoothing -/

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

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem average_agree {r : ℝ} (hw : UnitKernel μ r w) {x : E}
    (h : EqOn f g (ball x r)) : average μ w f x = average μ w g x := by
  rw [average_apply,average_apply]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : w t = 0
  · rw [ht,zero_smul,zero_smul]
  have hx : x-t ∈ ball x r := by
    rw [mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    simpa [mem_ball] using hw.support ht
  rw [h hx]

theorem LocalSmall.average_zero {r : ℝ} (h : LocalSmall μ l U u)
    (hu : LocalSmooth U u) (ho : IsOpen U) (hw : UnitKernel μ r w)
    {x : E} (hx : closedBall x r ⊆ U) {v : ι → E → F}
    (hv : ∀ i, EqOn (v i) (u i) (ball x r)) :
    Tendsto (fun i => average μ w (v i) x) l (𝓝 0) := by
  obtain ⟨χ,hχ,hs,hχ'⟩ := compact_cutoff (isCompact_closedBall _ _) ho hx
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨δ,hd,hδ⟩ := uniform_bound μ (F := F) (average μ w)
    (fun f _ c => average_smul μ w f c)
    (square_nonneg μ w) (fun _ hf => hw.test.pointwise hf) he
  filter_upwards [(h.cut hu hχ hs).eventually (gt_mem_nhds hd)] with i hi
  have ha : EqOn (v i) (χ • u i) (ball x r) := by
    intro z hz
    change v i z = χ z • u i z
    rw [hχ' z (ball_subset_closedBall hz),one_smul,hv i hz]
  rw [dist_zero_right,average_agree hw ha]
  exact hδ _ (hu.test hχ hs i) hi _

theorem limit_equation [CompleteSpace G] [l.NeBot]
    {v : ι → E → G} {D : (E →L[ℝ] F) →L[ℝ] G} {r : ℝ}
    (hu : ∀ i, Test (u i)) (hw : UnitKernel μ r w)
    (hc : TendstoUniformly (fun i => fderiv ℝ (average μ w (u i))) (fderiv ℝ f) l)
    (ho : IsOpen U) (hv : LocalSmall μ l U v) (hs : LocalSmooth U v)
    {x : E} (hx : closedBall x r ⊆ U)
    (he : ∀ i, EqOn (linearDer D (u i)) (v i) (ball x r)) [CompleteSpace F] :
    D (fderiv ℝ f x) = 0 := by
  have ht := D.continuous.continuousAt.tendsto.comp (hc.tendsto_at x)
  apply tendsto_nhds_unique ht
  exact (hv.average_zero hs ho hw hx he).congr fun i => by
    rw [hw.test.average_der (hu i)]
    rfl

end Regularity
end Jet.Smoothing

end
end ConjectureE.GeometricCohomology
