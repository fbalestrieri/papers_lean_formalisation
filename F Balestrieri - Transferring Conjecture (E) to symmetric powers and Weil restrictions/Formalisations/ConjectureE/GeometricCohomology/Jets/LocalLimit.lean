import ConjectureE.GeometricCohomology.Jets.PartitionControl

/-! # Gluing smooth local limits in the quadratic norm -/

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

variable [T2Space X] [CompactSpace X]
    {u : ι → Form a ⊤ n} {f : E → Alt E n} {K : Set E}

omit [CompactSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem extend_chart (hc : IsCompact K) (hx : K ⊆ (a.chart x).source)
    (hf : ∀ z ∈ (a.chart x).source, ContDiffAt ℝ ∞ f z) :
    ∃ v : Form a ⊤ n, ∀ z ∈ K, a.inChart v.val x z = f z := by
  obtain ⟨χ,hχ,hs,hh⟩ := compact_cutoff hc (a.chart x).open_source hx
  have ht : tsupport (χ • f) ⊆ tsupport χ := by
    refine closure_mono (fun z hz h => hz ?_)
    change χ z • f z = 0
    rw [show χ z = 0 from h,zero_smul]
  have hg : Test (χ • f) := by
    refine ⟨contDiff_iff_contDiffAt.mpr fun z => ?_,
      (show IsCompact (tsupport χ) from hχ.compact).of_isClosed_subset (isClosed_tsupport _) ht⟩
    by_cases hz : z ∈ (a.chart x).source
    · exact hχ.smooth.contDiffAt.smul (hf z hz)
    exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hs (ht h))))
  refine ⟨transfer hg (ht.trans hs),fun z hz => ?_⟩
  rw [← present_mem _ (hx hz),present_transfer]
  change χ z • f z = _
  rw [hh z hz,one_smul]

omit [FiniteDimensional ℝ E] [T2Space X] [CompactSpace X] in
theorem part_square (hi : x ∈ b.indices) (hc : IsCompact K) (hx : K ⊆ (a.chart x).source)
    (u : Form a ⊤ n) :
    localSquare μ x K (part b x u) ≤ localSquare μ x K u := by
  apply setIntegral_mono_on (chart_integrable _ hc hx) (chart_integrable _ hc hx) hc.measurableSet
  intro z _
  have hn : 0 ≤ b.f x (a.chart x z) := b.nonneg _ _
  have hr : b.f x (a.chart x z) ≤ 1 :=
    (Finset.single_le_sum (f := fun i => b.f i (a.chart x z))
      (fun i _ => b.nonneg i _) hi).trans_eq (b.total _)
  rw [part_at,norm_smul,Real.norm_eq_abs,abs_of_nonneg hn]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hr) 2

def InChartLimit (μ : Measure E) (l : Filter ι) (u : ι → Form a ⊤ n) (x : X)
    (f : E → Alt E n) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ (a.chart x).source →
    Tendsto (fun i => ∫ z in K, ‖a.inChart (u i).val x z - f z‖^2 ∂μ) l (𝓝 0)

theorem glue_chart (ha : a.Oriented) (hi : x ∈ b.indices)
    (hx : tsupport (b.f x) ⊆ (a.chart x).target)
    (hf : ∀ z ∈ (a.chart x).source, ContDiffAt ℝ ∞ f z)
    (he : InChartLimit μ l u x f) :
    ∃ v : Form a ⊤ n, Small μ l (fun i => part b x (u i) - v) := by
  have hc := piece_compact hx
  have hs := piece_subset hx
  obtain ⟨v,hv⟩ := extend_chart hc hs hf
  have hd : (fun i => part b x (u i) - part b x v) = fun i => part b x (u i - v) :=
    funext fun _ => ((cut b x n).act.map_sub _ _).symm
  refine ⟨part b x v,?_⟩
  rw [hd]
  refine small_of_supported ha (isClosed_tsupport _).isCompact hx
    (Eventually.of_forall fun _ => support_part _ _ _) ?_
  refine squeeze_zero (fun _ => square_nonneg _ _) ?_ (he _ hc hs)
  intro i
  rw [← local_eq_present _ hc hs (piece_support hx (u i-v))]
  apply (part_square hi hc hs (u i-v)).trans
  apply le_of_eq
  apply setIntegral_congr_fun hc.measurableSet
  intro z hz
  dsimp only
  rw [← hv z hz]
  rfl

theorem glue_limit (ha : a.Oriented)
    (hf : ∀ x : X, ∃ f : E → Alt E n, (∀ z ∈ (a.chart x).source, ContDiffAt ℝ ∞ f z) ∧
      InChartLimit μ l u x f) :
    ∃ v : Form a ⊤ n, Small μ l (fun i => u i - v) := by
  obtain ⟨b,hb⟩ := chart_partition a
  choose f hs he using hf
  have hh (x : X) (hx : x ∈ b.indices) :=
    glue_chart ha hx (hb x) (hs x) (he x)
  choose! v hv using hh
  have hl := Small.sum b.indices (fun x i => part b x (u i) - v x) hv
  have hz (i : ι) : ∑ x ∈ b.indices, part b x (u i) = u i := part_sum b _
  simp_rw [Finset.sum_sub_distrib,hz] at hl
  exact ⟨_,hl⟩

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
