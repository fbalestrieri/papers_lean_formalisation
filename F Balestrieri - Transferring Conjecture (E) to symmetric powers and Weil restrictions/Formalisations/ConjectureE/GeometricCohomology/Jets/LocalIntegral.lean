import ConjectureE.GeometricCohomology.Jets.FormTests

/-! # A local integral bound for positive top forms -/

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

variable [T2Space X] [CompactSpace X] {K : Set E}

omit [MeasurableSpace E] [BorelSpace E] in
theorem bounded_cutoff {U : Set E} (hc : IsCompact K) (ho : IsOpen U) (hk : K ⊆ U) :
    ∃ χ : E → ℝ, Test χ ∧ tsupport χ ⊆ U ∧ (∀ z, χ z ∈ Icc (0:ℝ) 1) ∧ ∀ z ∈ K, χ z = 1 := by
  obtain ⟨g,hg,hs,h⟩ := compact_cutoff hc ho hk
  let d := fun z => g z ^ 2 + (1 - g z)^2
  have hd (z) : 0 < d z := by unfold d; nlinarith [sq_nonneg (g z - 1/2)]
  let χ := fun z => g z ^ 2 / d z
  have ht : tsupport χ ⊆ tsupport g := by
    apply closure_mono
    intro z hz h'
    exact hz (by simp [χ,h'])
  refine ⟨χ,⟨(hg.smooth.pow 2).div ((hg.smooth.pow 2).add
    ((contDiff_const.sub hg.smooth).pow 2)) (fun z => (hd z).ne'),
    (show IsCompact (tsupport g) from hg.compact).of_isClosed_subset (isClosed_tsupport _) ht⟩,
    ht.trans hs,fun z => ⟨div_nonneg (sq_nonneg _) (hd z).le,
    (div_le_one (hd z)).mpr (le_add_of_nonneg_right (sq_nonneg _))⟩,?_⟩
  intro z hz
  simp [χ,d,h z hz]

omit [CompactSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem chart_cutoff (hc : IsCompact K) (hx : K ⊆ (a.chart x).source) :
    ∃ f : X → ℝ, SmoothScalar a f ∧ tsupport f ⊆ (a.chart x).target ∧
      (∀ y, f y ∈ Icc (0:ℝ) 1) ∧ ∀ z ∈ K, f (a.chart x z) = 1 := by
  obtain ⟨χ,hχ,hs,hb,he⟩ := bounded_cutoff hc (a.chart x).open_source hx
  let f := (a.chart x).target.indicator (χ ∘ (a.chart x).symm)
  have ht : tsupport f ⊆ (a.chart x).target := by
    have hh := (show IsCompact (tsupport χ) from hχ.compact).image_of_continuousOn
      ((a.chart x).continuousOn.mono hs)
    refine Subset.trans (closure_minimal ?_ hh.isClosed) (chart_image_subset hs)
    intro y hy
    have hy' : y ∈ (a.chart x).target := by_contra fun h => hy (indicator_of_notMem h _)
    refine ⟨_,subset_tsupport _ ?_,(a.chart x).right_inv hy'⟩
    exact fun h => hy ((indicator_of_mem hy' _).trans h)
  refine ⟨f,?_,ht,?_,?_⟩
  · intro y z hz
    by_cases hm : a.chart y z ∈ (a.chart x).target
    · apply (hχ.smooth.contDiffAt.comp z (a.smooth y x z hz hm)).congr_of_eventuallyEq
      filter_upwards [((a.chart y).continuousAt hz).preimage_mem_nhds
        ((a.chart x).open_target.mem_nhds hm)] with t hv
      exact indicator_of_mem (show a.chart y t ∈ (a.chart x).target from hv)
        (χ ∘ (a.chart x).symm)
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (((a.chart y).continuousAt hz).tendsto.eventually
        (notMem_tsupport_iff_eventuallyEq.mp (fun h => hm (ht h))))
  · intro y
    by_cases hy : y ∈ (a.chart x).target
    · rw [show f y = _ from indicator_of_mem hy _]
      exact hb _
    rw [show f y = 0 from indicator_of_notMem hy _]
    exact ⟨le_rfl,zero_le_one⟩
  intro z hz
  rw [show f _ = _ from indicator_of_mem ((a.chart x).map_source (hx hz)) _,
    Function.comp_apply,(a.chart x).left_inv (hx hz),he z hz]

omit [FiniteDimensional ℝ E] [T2Space X] in
theorem coefficient_integrable (β : Basis (Fin n) ℝ E) {u : Form a ⊤ n}
    (hu : tsupport u.val ⊆ (a.chart x).target) : Integrable (coefficient β x u) μ := by
  let L : Alt E n →L[ℝ] ℝ := ContinuousAlternatingMap.apply ℝ E ℝ β
  exact L.integrable_comp ((test_present hu).cont.integrable_of_hasCompactSupport
    (test_present hu).compact)

theorem local_integral_le (ha : a.Oriented) (β : Basis (Fin n) ℝ E)
    (hc : IsCompact K) (hx : K ⊆ (a.chart x).source)
    {u : Form a ⊤ n} (hu : ∀ y, 0 ≤ u.val y β) :
    (∫ z in K, a.inChart u.val x z β ∂β.addHaar) ≤ DeRham.integral ha β u := by
  obtain ⟨f,hf,hs,hb,he⟩ := chart_cutoff hc hx
  let w : Form a ⊤ n := ⟨_,hf.act u⟩
  have hw : tsupport w.val ⊆ (a.chart x).target := by
    refine Subset.trans (closure_mono ?_) hs
    intro y hy ht
    have hh : w.val y = f y • u.val y := rfl
    exact hy (by rw [hh,ht,zero_smul])
  have hv (y) : w.val y β = f y * u.val y β := rfl
  have hn : ∀ y, 0 ≤ w.val y β := fun y => (hv y).symm ▸ mul_nonneg (hb y).1 (hu y)
  have ht : DeRham.integral ha β w ≤ DeRham.integral ha β u := by
    rw [← sub_nonneg,← map_sub]
    apply DeRham.integral_nonneg
    intro y
    change 0 ≤ u.val y β - w.val y β
    rw [hv,sub_nonneg]
    exact mul_le_of_le_one_left (hu y) (hb y).2
  have hh : (∫ z in K, a.inChart u.val x z β ∂β.addHaar) =
      ∫ z in K, coefficient β x w z ∂β.addHaar := by
    apply setIntegral_congr_fun hc.measurableSet
    intro z hz
    dsimp only
    rw [coefficient_value β w (hx hz),hv,he z hz,one_mul]
    exact coefficient_det β _ _
  rw [hh]
  refine le_trans ?_ ht
  rw [DeRham.integral_eq ha β hw]
  exact setIntegral_le_integral (coefficient_integrable β hw)
    (Eventually.of_forall fun z => coefficient_nonneg ha β hn x z)

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
