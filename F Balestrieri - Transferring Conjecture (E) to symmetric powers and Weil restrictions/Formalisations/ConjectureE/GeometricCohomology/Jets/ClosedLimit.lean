import ConjectureE.GeometricCohomology.Jets.LocalLimit

/-! # Uniqueness and closedness of smooth local limits -/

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

open DeRham TopologicalSpace Module
open scoped Pointwise
variable {X : TopCat.{0}} {a : Atlas E X} {x : X} {n m k : ℕ}

attribute [local instance] formGroup altGroup altSpace
open Multiplier
variable {ι : Type} {l : Filter ι} {b : DeRham.Partition a}

variable [l.NeBot] {u : ι → Form a ⊤ n} {v : Form a ⊤ n} {f : E → Alt E n}

omit [FiniteDimensional ℝ E] in
theorem limit_square_zero (hu : Small μ l (fun i => u i-v)) (he : InChartLimit μ l u x f)
    (hf : ∀ z ∈ (a.chart x).source, ContDiffAt ℝ ∞ f z)
    {K : Set E} (hc : IsCompact K) (hx : K ⊆ (a.chart x).source) :
    (∫ z in K, ‖a.inChart v.val x z - f z‖^2 ∂μ) = 0 := by
  have hh := ((hu x K hc hx).const_mul 2).add ((he K hc hx).const_mul 2)
  rw [mul_zero,add_zero] at hh
  have hg (w : Form a ⊤ n) : IntegrableOn (fun z => ‖a.inChart w.val x z - f z‖^2) K μ :=
    (((chart_continuous w hx).sub
      (show ContinuousOn f K from fun z hz => (hf z (hx hz)).continuousAt.continuousWithinAt)
      ).norm.pow _).integrableOn_compact hc
  refine le_antisymm (ge_of_tendsto hh (Eventually.of_forall fun i => ?_))
    (MeasureTheory.integral_nonneg (fun _ => sq_nonneg _))
  have hi := chart_integrable (μ := μ) (u i-v) hc hx
  unfold localSquare
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add (hi.const_mul _) ((hg _).const_mul _)]
  apply setIntegral_mono_on (hg v) ((hi.const_mul _).add ((hg _).const_mul _)) hc.measurableSet
  intro z _
  change ‖a.inChart v.val x z - f z‖^2 ≤
    2 * ‖a.inChart (u i).val x z - a.inChart v.val x z‖^2 +
    2 * ‖a.inChart (u i).val x z - f z‖^2
  rw [norm_sub_rev (a.inChart (u i).val x z) (a.inChart v.val x z)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub _
    (a.inChart (u i).val x z) _) 2).trans (by
      nlinarith [sq_nonneg (‖a.inChart v.val x z - a.inChart (u i).val x z‖ -
        ‖a.inChart (u i).val x z - f z‖)])

theorem limit_eq (hu : Small μ l (fun i => u i-v)) (he : InChartLimit μ l u x f)
    (hf : ∀ z ∈ (a.chart x).source, ContDiffAt ℝ ∞ f z)
    (z : E) (hz : z ∈ (a.chart x).source) : a.inChart v.val x z = f z := by
  by_contra ht
  let g := fun t => ‖a.inChart v.val x t - f t‖^2
  have hp : g z ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ht))
  have hg : ContinuousAt g z :=
    (((Form.smooth v _ hz trivial).continuousAt.sub (hf z hz).continuousAt).norm.pow _)
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem ((a.chart x).open_source.mem_nhds hz) (hg.eventually_ne hp))
  have hs : closedBall z r ⊆ (a.chart x).source := fun y hy => (h hy).1
  have hi : IntegrableOn g (closedBall z r) μ :=
    (((chart_continuous v hs).sub
      (show ContinuousOn f (closedBall z r) from
        fun t ht => (hf t (hs ht)).continuousAt.continuousWithinAt)).norm.pow _).integrableOn_compact
        (isCompact_closedBall z r)
  apply (limit_square_zero hu he hf (isCompact_closedBall z r) hs).not_gt
  apply (integral_pos_iff_support_of_nonneg (fun t => sq_nonneg _) hi).mpr
  have hc : closedBall z r ⊆ Function.support g := fun t ht => (h ht).2
  apply lt_of_lt_of_le _ (measure_mono hc)
  rw [Measure.restrict_apply_self]
  exact measure_closedBall_pos μ _ hr

theorem glue_closed_limit [CompactSpace X] [T2Space X] (ha : a.Oriented)
    (hf : ∀ x : X, ∃ f : E → Alt E n, (∀ z ∈ (a.chart x).source, ContDiffAt ℝ ∞ f z) ∧
      (∀ z ∈ (a.chart x).source, extDeriv f z = 0) ∧ InChartLimit μ l u x f) :
    ∃ v : Form a ⊤ n, d a ⊤ n v = 0 ∧ Small μ l (fun i => u i - v) := by
  choose f hs hd he using hf
  obtain ⟨v,hv⟩ := glue_limit ha (fun x => ⟨f x,hs x,he x⟩)
  refine ⟨v,?_,hv⟩
  apply Subtype.ext
  funext x
  have hh : a.inChart v.val x =ᶠ[𝓝 (a.centre x)] f x :=
    ((a.chart x).open_source.eventually_mem (a.centre_mem x)).mono
      (limit_eq hv (he x) (hs x))
  rw [← a.inChart_centre (d a ⊤ n v).val x,d_chart v (a.centre_mem x) trivial,hh.extDeriv_eq,
    hd x _ (a.centre_mem x)]
  rfl

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
