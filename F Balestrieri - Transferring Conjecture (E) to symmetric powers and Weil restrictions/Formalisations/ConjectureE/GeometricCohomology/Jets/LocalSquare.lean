import ConjectureE.GeometricCohomology.Jets.SquareTransition

/-! # Local square convergence of differential forms -/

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

variable {ι : Type} {l : Filter ι} {K : Set E} {u v : ι → Form a ⊤ n}

def Small (μ : Measure E) (l : Filter ι) (u : ι → Form a ⊤ n) : Prop :=
  ∀ (x : X) (K : Set E), IsCompact K → K ⊆ (a.chart x).source →
    Tendsto (fun i => localSquare μ x K (u i)) l (𝓝 0)

def LocalCauchy (μ : Measure E) (l : Filter ι) (u : ι → Form a ⊤ n) : Prop :=
  Small μ (l.curry l) (fun z : ι × ι => u z.1 - u z.2)

omit [FiniteDimensional ℝ E] in
theorem local_add (u v : Form a ⊤ n) (hc : IsCompact K) (hx : K ⊆ (a.chart x).source) :
    localSquare μ x K (u + v) ≤ 2 * localSquare μ x K u + 2 * localSquare μ x K v := by
  have hu := chart_integrable (μ := μ) u hc hx
  have hv := chart_integrable (μ := μ) v hc hx
  unfold localSquare
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hu.const_mul _) (hv.const_mul _)]
  apply setIntegral_mono_on (chart_integrable _ hc hx)
    ((hu.const_mul _).add (hv.const_mul _)) hc.measurableSet
  intro z hz
  change ‖a.inChart u.val x z + a.inChart v.val x z‖^2 ≤
    2 * ‖a.inChart u.val x z‖^2 + 2 * ‖a.inChart v.val x z‖^2
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    (by nlinarith [sq_nonneg (‖a.inChart u.val x z‖ - ‖a.inChart v.val x z‖)])

omit [FiniteDimensional ℝ E] in
theorem Small.add (hu : Small μ l u) (hv : Small μ l v) : Small μ l (fun i => u i + v i) := by
  intro x K hc hx
  have he := ((hu x K hc hx).const_mul 2).add ((hv x K hc hx).const_mul 2)
  rw [mul_zero,add_zero] at he
  exact squeeze_zero (fun _ => local_nonneg _ _ _ _)
    (fun _ => local_add _ _ hc hx) he

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem Small.zero (μ : Measure E) (l : Filter ι) (a : Atlas E X) (n : ℕ) :
    Small μ l (fun _ => (0 : Form a ⊤ n)) := by
  intro x K _ _
  have he : localSquare μ x K (0 : Form a ⊤ n) = 0 := by
    unfold localSquare
    change (∫ _ in K, ‖(0 : Alt E n)‖^2 ∂μ) = 0
    simp
  simp only [he]
  exact tendsto_const_nhds

omit [FiniteDimensional ℝ E] in
theorem Small.sum {κ : Type} (s : Finset κ) (w : κ → ι → Form a ⊤ n)
    (h : ∀ i ∈ s, Small μ l (w i)) : Small μ l (fun j => ∑ i ∈ s, w i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Small.zero μ l a n
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {S : Set X}

theorem small_of_supported [CompactSpace X] [T2Space X] (ha : a.Oriented)
    (hs : IsCompact S) (hx : S ⊆ (a.chart x).target)
    (hu : ∀ᶠ i in l, tsupport (u i).val ⊆ S)
    (ht : Tendsto (fun i => square μ (present x (u i))) l (𝓝 0)) : Small μ l u := by
  intro y K hc hy
  obtain ⟨B,_,hB⟩ := compare_supported μ n ha hc hy hs hx
  have he := ht.const_mul B
  rw [mul_zero] at he
  exact squeeze_zero' (Eventually.of_forall fun _ => local_nonneg _ _ _ _)
    (hu.mono fun _ hi => hB _ hi) he

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem Small.to_chart (h : Small μ l u) (hs : IsCompact S) (hx : S ⊆ (a.chart x).target)
    (hu : ∀ᶠ i in l, tsupport (u i).val ⊆ S) :
    Tendsto (fun i => square μ (present x (u i))) l (𝓝 0) := by
  have hc := hs.image_of_continuousOn ((a.chart x).symm.continuousOn.mono hx)
  have ht : (a.chart x).symm '' S ⊆ (a.chart x).source :=
    image_subset_iff.mpr (fun _ hz => (a.chart x).map_target (hx hz))
  exact (h x _ hc ht).congr' (hu.mono fun _ hi =>
    local_eq_present _ hc ht (support_present hs hx hi))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem support_sub {w v : Form a ⊤ n} (hw : tsupport w.val ⊆ S) (hv : tsupport v.val ⊆ S) :
    tsupport (w-v).val ⊆ S :=
  (tsupport_sub _ _).trans (union_subset hw hv)

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem LocalCauchy.to_chart (h : LocalCauchy μ l u) (hs : IsCompact S)
    (hx : S ⊆ (a.chart x).target) (hu : ∀ i, tsupport (u i).val ⊆ S) :
    CauchySquare μ l (fun i => present x (u i)) := by
  have he := Small.to_chart h hs hx (Eventually.of_forall
    fun z => support_sub (hu z.1) (hu z.2))
  intro ε hε
  have ht := he.eventually (gt_mem_nhds hε)
  rw [eventually_curry_iff] at ht
  simpa only [present_sub] using ht

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
