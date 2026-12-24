import ConjectureE.GeometricCohomology.Jets.FormMultiplier
import ConjectureE.GeometricCohomology.Jets.CompactCutoff

/-! # Local regularization in a single chart -/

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

variable [T2Space X] [CompactSpace X] {u : ι → Form a ⊤ n}

open Classical in
def regularize (μ : Measure E) (x : X) (r : ℝ) (w : Form a ⊤ n) : Form a ⊤ n :=
  let f := average μ (kernel μ r) (present x w)
  if h : Test f ∧ tsupport f ⊆ (a.chart x).source then transfer h.1 h.2 else 0

omit [CompactSpace X] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem regularize_eq {r : ℝ} {w : Form a ⊤ n}
    (ht : Test (average μ (kernel μ r) (present x w)))
    (hs : tsupport (average μ (kernel μ r) (present x w)) ⊆ (a.chart x).source) :
    regularize μ x r w = transfer ht hs := by
  simp only [regularize,dif_pos (And.intro ht hs)]

omit [CompactSpace X] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem regularize_value {r : ℝ} {w : Form a ⊤ n} {T : Set E} (hT : T ⊆ (a.chart x).source)
    (ht : Test (average μ (kernel μ r) (present x w)))
    (hs : tsupport (average μ (kernel μ r) (present x w)) ⊆ T) :
    present x (regularize μ x r w) = average μ (kernel μ r) (present x w) ∧
      tsupport (regularize μ x r w).val ⊆ a.chart x '' T := by
  rw [regularize_eq ht (hs.trans hT)]
  exact ⟨present_transfer _ _,(support_transfer _ _).trans (image_mono hs)⟩

omit [FiniteDimensional ℝ E] [CompactSpace X] [T2Space X] [MeasurableSpace E]
  [BorelSpace E] in
theorem chart_image_subset {T : Set E} (hT : T ⊆ (a.chart x).source) :
    a.chart x '' T ⊆ (a.chart x).target :=
  image_subset_iff.mpr (fun _ hz => (a.chart x).map_source (hT hz))

theorem regularize_support (μ : Measure E) [μ.IsAddHaarMeasure] {S : Set X}
    (hs : IsCompact S) (hx : S ⊆ (a.chart x).target) (hu : ∀ i, tsupport (u i).val ⊆ S) :
    ∃ V : Set X, S ⊆ V ∧ IsCompact V ∧ V ⊆ (a.chart x).target ∧
      ∀ᶠ z : ℝ × ι in iter l,
        present x (regularize μ x z.1 (u z.2)) = average μ (kernel μ z.1) (present x (u z.2)) ∧
        tsupport (regularize μ x z.1 (u z.2)).val ⊆ V := by
  have hc := hs.image_of_continuousOn ((a.chart x).symm.continuousOn.mono hx)
  have he : (a.chart x).symm '' S ⊆ (a.chart x).source :=
    image_subset_iff.mpr (fun _ hz => (a.chart x).map_target (hx hz))
  obtain ⟨T,hT,hcT,ht,h⟩ := support_buffer (F := Alt E n) μ hc (a.chart x).open_source he
  refine ⟨a.chart x '' T,?_,hcT.image_of_continuousOn ((a.chart x).continuousOn.mono ht),
    chart_image_subset ht,?_⟩
  · intro y hy
    exact ⟨_,hT (mem_image_of_mem _ hy),(a.chart x).right_inv (hx hy)⟩
  rw [eventually_curry_iff]
  filter_upwards [h,self_mem_nhdsWithin] with r hr hp
  exact Eventually.of_forall fun i => regularize_value ht
    ((kernel_test μ hp).avg (test_present ((hu i).trans hx)))
    (hr _ (support_present hs hx (hu i)))

theorem regularize_small [l.NeBot] (ha : a.Oriented) {S : Set X}
    (hs : IsCompact S) (hx : S ⊆ (a.chart x).target) (hu : ∀ i, tsupport (u i).val ⊆ S)
    (hc : LocalCauchy μ l u) :
    Small μ (iter l) (fun z => regularize μ x z.1 (u z.2) - u z.2) := by
  obtain ⟨V,hV,hv,ht,h⟩ := regularize_support (l := l) μ hs hx hu
  refine small_of_supported ha hv ht (h.mono fun z hz =>
    support_sub hz.2 ((hu z.2).trans hV)) ?_
  refine ((hc.to_chart hs hx hu).smooth
    (fun i => test_present ((hu i).trans hx))).congr' ?_
  filter_upwards [h] with z hz
  rw [present_sub,hz.1]

omit [CompactSpace X] [T2Space X] [MeasurableSpace E] [BorelSpace E] in
theorem Multiplier.chart_action (A : Multiplier a n m) {S : Set X}
    (hs : IsCompact S) (hx : S ⊆ (a.chart x).target) :
    ∃ C : E → Alt E n →L[ℝ] Alt E m, Test C ∧ ∀ w : Form a ⊤ n,
      tsupport w.val ⊆ S → present x (A.act w) = fun z => C z (present x w z) := by
  have hc := hs.image_of_continuousOn ((a.chart x).symm.continuousOn.mono hx)
  have he : (a.chart x).symm '' S ⊆ (a.chart x).source :=
    image_subset_iff.mpr (fun _ hz => (a.chart x).map_target (hx hz))
  obtain ⟨C,hC,h⟩ := compact_extension hc (a.chart x).open_source he (A.smooth x)
  refine ⟨C,hC,fun w hw => ?_⟩
  funext z
  by_cases hz : z ∈ (a.chart x).source
  · by_cases ht : a.chart x z ∈ S
    · have hp : z ∈ (a.chart x).symm '' S := ⟨_,ht,(a.chart x).left_inv hz⟩
      rw [present_mem _ hz,present_mem _ hz,A.equation _ _ _ hz,h hp]
    have hn : a.chart x z ∉ tsupport w.val := fun hm => ht (hw hm)
    rw [present_vanish w hn,present_vanish (A.act w) (fun hm => hn (A.support w hm)),map_zero]
  rw [present_zero _ hz,present_zero _ hz,map_zero]

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
