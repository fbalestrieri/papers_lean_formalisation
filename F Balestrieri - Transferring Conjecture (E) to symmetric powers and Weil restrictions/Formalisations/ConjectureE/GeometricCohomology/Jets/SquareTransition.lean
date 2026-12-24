import ConjectureE.GeometricCohomology.Jets.FormTransfer

/-! # Bounding the square norm of a supported form across coordinate changes -/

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

variable {K : Set E} {y : X}

def localSquare (μ : Measure E) (x : X) (K : Set E) (u : Form a ⊤ n) : ℝ :=
  ∫ z in K, ‖a.inChart u.val x z‖^2 ∂μ

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem local_nonneg (μ : Measure E) (x : X) (K : Set E) (u : Form a ⊤ n) :
    0 ≤ localSquare μ x K u := integral_nonneg (fun _ => sq_nonneg _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem chart_continuous (u : Form a ⊤ n) (hK : K ⊆ (a.chart x).source) :
    ContinuousOn (a.inChart u.val x) K :=
  fun _ hz => (Form.smooth u _ (hK hz) trivial).continuousAt.continuousWithinAt

omit [FiniteDimensional ℝ E] in
theorem chart_integrable (u : Form a ⊤ n) (hc : IsCompact K) (hK : K ⊆ (a.chart x).source) :
    IntegrableOn (fun z => ‖a.inChart u.val x z‖^2) K μ :=
  ((chart_continuous u hK).norm.pow _).integrableOn_compact hc

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem change_derivative (hx : K ⊆ (a.chart x).source)
    (hy : MapsTo (a.chart x) K (a.chart y).target) :
    ContinuousOn (fderiv ℝ (a.transition x y)) K :=
  fun z hz => ((a.smooth x y z (hx hz) (hy hz)).fderiv_right
    (m := ∞) le_rfl).continuousAt.continuousWithinAt

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem change_bound (n : ℕ) (ha : a.Oriented) (hc : IsCompact K)
    (hx : K ⊆ (a.chart x).source) (hy : MapsTo (a.chart x) K (a.chart y).target) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ K,
      (‖fderiv ℝ (a.transition x y) z‖^n)^2 ≤ B * |(fderiv ℝ (a.transition x y) z).det| := by
  let D := fderiv ℝ (a.transition x y)
  have he : ContinuousOn D K := change_derivative hx hy
  have ht : ContinuousOn (fun z => |(D z).det|) K :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn he).abs
  have hp (z) (hz : z ∈ K) : 0 < |(D z).det| := abs_pos.mpr (ha x y z (hx hz) (hy hz)).ne'
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn
    (((he.norm.pow n).pow 2).div ht (fun z hz => (hp z hz).ne'))
  refine ⟨max B 1,lt_max_of_lt_right one_pos,fun z hz => ?_⟩
  exact (div_le_iff₀ (hp z hz)).mp ((le_abs_self _).trans ((hB z hz).trans (le_max_left _ _)))

theorem compare_overlap (μ : Measure E) [μ.IsAddHaarMeasure] (n : ℕ) (ha : a.Oriented)
    (hc : IsCompact K) (hx : K ⊆ (a.chart x).source)
    (hy : MapsTo (a.chart x) K (a.chart y).target) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : Form a ⊤ n,
      localSquare μ x K u ≤ B * localSquare μ y (a.transition x y '' K) u := by
  let e := a.transition x y
  let D := fderiv ℝ e
  have hd (z) (hz : z ∈ K) : HasFDerivWithinAt e (D z) K z :=
    ((a.smooth x y z (hx hz) (hy hz)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hi : InjOn e K := ((a.chart x).trans (a.chart y).symm).injOn.mono
    (by intro z hz; exact ⟨hx hz,hy hz⟩)
  have he : ContinuousOn e K := fun z hz => (hd z hz).continuousWithinAt
  have hj : MapsTo e K (a.chart y).source := fun _ hz => a.change_mem (hy hz)
  have ht : ContinuousOn (fun z => |(D z).det|) K :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn (change_derivative hx hy)).abs
  obtain ⟨B,hB,h⟩ := change_bound n ha hc hx hy
  refine ⟨B,hB,fun u => ?_⟩
  have hu : ContinuousOn (fun z => ‖a.inChart u.val y (e z)‖^2) K :=
    ((chart_continuous u (Subset.refl (a.chart y).source)).comp he hj).norm.pow _
  unfold localSquare
  rw [integral_image_eq_integral_abs_det_fderiv_smul μ hc.measurableSet hd hi,
    ← integral_const_mul]
  apply setIntegral_mono_on (chart_integrable u hc hx)
    ((continuousOn_const.mul (ht.smul hu)).integrableOn_compact hc) hc.measurableSet
  intro z hz
  rw [a.inChart_change _ (hx hz) (hy hz),pull,Pi.mul_apply,smul_eq_mul]
  have h₁ := (a.inChart u.val y (e z)).norm_compContinuousLinearMap_le (D z)
  rw [Fintype.card_fin] at h₁
  refine (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans ?_
  rw [mul_pow,← mul_assoc B,mul_comm (‖_‖^2)]
  exact mul_le_mul_of_nonneg_right (h z hz) (sq_nonneg _)

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem local_present (u : Form a ⊤ n) (hc : IsCompact K) (hx : K ⊆ (a.chart x).source) :
    localSquare μ x K u = ∫ z in K, ‖present x u z‖^2 ∂μ := by
  apply setIntegral_congr_fun hc.measurableSet
  intro z hz
  dsimp only
  rw [present_mem u (hx hz)]

omit [FiniteDimensional ℝ E] in
theorem local_le_present [CompactSpace X] (u : Form a ⊤ n)
    (hu : tsupport u.val ⊆ (a.chart x).target) (hc : IsCompact K) (hx : K ⊆ (a.chart x).source) :
    localSquare μ x K u ≤ square μ (present x u) := by
  rw [local_present u hc hx]
  exact setIntegral_le_integral (square_integrable (test_present hu).cont (test_present hu).compact)
    (Eventually.of_forall (fun _ => sq_nonneg _))

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem local_eq_present (u : Form a ⊤ n) (hc : IsCompact K)
    (hx : K ⊆ (a.chart x).source) (hu : tsupport (present x u) ⊆ K) :
    localSquare μ x K u = square μ (present x u) := by
  rw [local_present u hc hx]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hu h))]
  simp

theorem compare_supported [CompactSpace X] [T2Space X] (μ : Measure E) [μ.IsAddHaarMeasure]
    (n : ℕ) (ha : a.Oriented) (hc : IsCompact K) (hx : K ⊆ (a.chart x).source)
    {S : Set X} (hs : IsCompact S) (hy : S ⊆ (a.chart y).target) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : Form a ⊤ n, tsupport u.val ⊆ S →
      localSquare μ x K u ≤ B * square μ (present y u) := by
  let T := K ∩ a.chart x ⁻¹' S
  have ht : T ⊆ K := inter_subset_left
  have h₁ : IsCompact T := hc.of_isClosed_subset
    (((a.chart x).continuousOn.mono hx).preimage_isClosed_of_isClosed hc.isClosed hs.isClosed) ht
  have h₂ : T ⊆ (a.chart x).source := ht.trans hx
  have h₃ : MapsTo (a.chart x) T (a.chart y).target := fun _ hz => hy hz.2
  obtain ⟨B,hB,h⟩ := compare_overlap μ n ha h₁ h₂ h₃
  have h₄ : IsCompact (a.transition x y '' T) := h₁.image_of_continuousOn
    (fun z hz => (a.smooth x y z (h₂ hz) (h₃ hz)).continuousAt.continuousWithinAt)
  have h₅ : a.transition x y '' T ⊆ (a.chart y).source :=
    image_subset_iff.mpr (fun _ hz => a.change_mem (h₃ hz))
  refine ⟨B,hB,fun u hu => ?_⟩
  have he : localSquare μ x K u = localSquare μ x T u := by
    have hh : K ∩ T = T := inter_eq_self_of_subset_right ht
    unfold localSquare
    rw [← hh,← setIntegral_indicator h₁.measurableSet]
    apply setIntegral_congr_fun hc.measurableSet
    intro z hz
    dsimp only
    by_cases hw : z ∈ T
    · rw [indicator_of_mem hw]
    have hv : a.chart x z ∉ tsupport u.val := fun h => hw ⟨hz,hu h⟩
    rw [indicator_of_notMem hw,← present_mem u (hx hz),present_vanish u hv]
    simp
  rw [he]
  exact (h u).trans (mul_le_mul_of_nonneg_left (local_le_present u (hu.trans hy) h₄ h₅) hB.le)

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
