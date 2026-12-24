import ConjectureE.GeometricCohomology.Jets.SmoothEquation

/-! # Compact extensions of coefficients and support control of smoothing -/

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

variable {K U : Set E} {r : ℝ} {f : E → F}

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem thick (K : Set E) (hr : 0 < r) : K ⊆ thickening r K :=
  fun x hx => mem_thickening_iff.mpr ⟨x,hx,by simpa only [dist_self]⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem compact_cutoff (hc : IsCompact K) (ho : IsOpen U) (hk : K ⊆ U) :
    ∃ χ : E → ℝ, Test χ ∧ tsupport χ ⊆ U ∧ ∀ z ∈ K, χ z = 1 := by
  obtain ⟨ε,hε,hinc⟩ := hc.exists_cthickening_subset_open ho hk
  obtain ⟨g,hg,hg',hg''⟩ := (isOpen_thickening (δ := ε) (E := K)).exists_contDiff_support_eq
    (n := ⊤)
  obtain ⟨h,hh,hh',hh''⟩ := hc.isClosed.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have he (z : E) : g z + h z ≠ 0 := by
    have hg₀ := (hg'' (mem_range_self z)).1
    have hh₀ := (hh'' (mem_range_self z)).1
    by_cases hz : z ∈ K
    · have hp : g z ≠ 0 := (show z ∈ Function.support g from hg.symm ▸ thick K hε hz)
      exact (add_pos_of_pos_of_nonneg (lt_of_le_of_ne hg₀ hp.symm) hh₀).ne'
    have hp : h z ≠ 0 := (show z ∈ Function.support h from hh.symm ▸ mem_compl hz)
    exact (add_pos_of_nonneg_of_pos hg₀ (lt_of_le_of_ne hh₀ hp.symm)).ne'
  let χ := fun z => g z / (g z + h z)
  have hs : tsupport χ ⊆ cthickening ε K := by
    refine Subset.trans (closure_mono ?_) (closure_thickening_subset_cthickening _ _)
    rw [← hg]
    exact fun z hz h' => hz (by simp [χ,h'])
  refine ⟨χ,⟨hg'.div (hg'.add hh') he,
    hc.cthickening.of_isClosed_subset (isClosed_tsupport _) hs⟩,hs.trans hinc,?_⟩
  intro z hz
  have hz' : h z = 0 := by
    by_contra ht
    have hm : z ∈ Function.support h := ht
    rw [hh] at hm
    exact hm hz
  have hp := he z
  simp only [χ,hz',add_zero] at hp ⊢
  exact div_self hp

omit [MeasurableSpace E] [BorelSpace E] in
theorem compact_extension (hc : IsCompact K) (ho : IsOpen U) (hk : K ⊆ U)
    (hf : ∀ z ∈ U, ContDiffAt ℝ ∞ f z) : ∃ g, Test g ∧ EqOn g f K := by
  obtain ⟨χ,hχ,hs,h⟩ := compact_cutoff hc ho hk
  refine ⟨fun z => χ z • f z,⟨contDiff_iff_contDiffAt.mpr ?_,
    hχ.compact.smul_right (f' := f)⟩,fun z hz => by simp only [h z hz,one_smul]⟩
  intro z
  by_cases hz : z ∈ U
  · exact hχ.smooth.contDiffAt.smul (hf z hz)
  apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (show z ∉ tsupport χ from fun ht => hz (hs ht))]
    with x hx
  rw [hx,Pi.zero_apply,zero_smul]

theorem supported_average (μ : Measure E) [μ.IsAddHaarMeasure] {ε : ℝ} (hr : 0 < r)
    (hε : r ≤ ε) (hf : tsupport f ⊆ K) :
    tsupport (average μ (kernel μ r) f) ⊆ cthickening ε K := by
  refine Subset.trans (closure_mono ?_) (closure_thickening_subset_cthickening _ _)
  intro x hx
  obtain ⟨s,hs,t,ht,rfl⟩ := Set.mem_add.mp
    (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hx)
  refine mem_thickening_iff.mpr ⟨t,hf (subset_tsupport _ ht),?_⟩
  rw [dist_eq_norm,add_sub_cancel_right]
  exact (show ‖s‖ < r by simpa [mem_ball] using kernel_support μ hr hs).trans_le hε

theorem support_buffer (μ : Measure E) [μ.IsAddHaarMeasure]
    (hc : IsCompact K) (ho : IsOpen U) (hk : K ⊆ U) :
    ∃ T : Set E, K ⊆ T ∧ IsCompact T ∧ T ⊆ U ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ f : E → F, tsupport f ⊆ K → tsupport (average μ (kernel μ r) f) ⊆ T := by
  obtain ⟨ε,hε,h⟩ := hc.exists_cthickening_subset_open ho hk
  refine ⟨cthickening ε K,(thick K hε).trans
    (subset_closure.trans (closure_thickening_subset_cthickening _ _)),hc.cthickening,h,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)] with r hr hs
  exact fun _ hf => supported_average μ hr (le_of_lt hs) hf

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
