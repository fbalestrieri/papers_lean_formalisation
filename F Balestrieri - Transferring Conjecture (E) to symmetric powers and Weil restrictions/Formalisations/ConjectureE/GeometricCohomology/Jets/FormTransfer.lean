import ConjectureE.GeometricCohomology.Jets.SquareLimits
import ConjectureE.GeometricCohomology.DeRham.Stokes

/-! # Transferring compactly supported test forms between a chart and the manifold -/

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

abbrev domain (a : Atlas E X) (x : X) : Opens X :=
  ⟨(a.chart x).target,(a.chart x).open_target⟩

variable [T2Space X] {f : E → Alt E n}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem support_transport (hf : Test f) (hs : tsupport f ⊆ (a.chart x).source) :
    tsupport (transport a x (domain a x) f) ⊆ a.chart x '' tsupport f := by
  refine closure_minimal ?_ ((show IsCompact (tsupport f) from hf.compact).image_of_continuousOn
    ((a.chart x).continuousOn.mono hs)).isClosed
  intro y hy
  have ht : y ∈ domain a x := by_contra fun h => hy (indicator_of_notMem h _)
  refine ⟨(a.chart x).symm y,?_,(a.chart x).right_inv ht⟩
  apply subset_tsupport
  intro he
  apply hy
  rw [transport,indicator_of_mem ht,pull,Atlas.transition,Function.comp_apply,a.chart_centre,he]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
theorem transport_top (hf : Test f) (hs : tsupport f ⊆ (a.chart x).source) :
    transport a x (domain a x) f ∈ Form a ⊤ n := by
  refine ⟨fun _ h => False.elim (h trivial),fun y z hz _ => ?_⟩
  by_cases ht : a.chart y z ∈ domain a x
  · have hm := transport_mem (a := a) (x := x) (U := domain a x) (f := f)
      (Subset.refl _) (fun _ _ _ => hf.smooth.contDiffAt)
    exact Form.smooth ⟨_,hm⟩ _ hz ht
  have hn : a.chart y z ∉ tsupport (transport a x (domain a x) f) := by
    intro hm
    obtain ⟨s,h',he⟩ := support_transport hf hs hm
    exact ht (he ▸ (a.chart x).map_source (hs h'))
  have he := Form.congr hz (notMem_tsupport_iff_eventuallyEq.mp hn)
  rw [a.inChart_zero] at he
  exact contDiffAt_const.congr_of_eventuallyEq he

def transfer (hf : Test f) (hs : tsupport f ⊆ (a.chart x).source) : Form a ⊤ n :=
  ⟨_,transport_top hf hs⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem support_transfer (hf : Test f) (hs : tsupport f ⊆ (a.chart x).source) :
    tsupport (transfer hf hs).val ⊆ a.chart x '' tsupport f := support_transport hf hs

omit [MeasurableSpace E] [BorelSpace E] in
theorem present_transfer (hf : Test f) (hs : tsupport f ⊆ (a.chart x).source) :
    present x (transfer hf hs) = f := by
  funext z
  by_cases hz : z ∈ (a.chart x).source
  · rw [present_mem _ hz]
    exact transport_chart (U := domain a x) hz ((a.chart x).map_source hz)
  rw [present_zero _ hz]
  exact (image_eq_zero_of_notMem_tsupport (fun h => hz (hs h))).symm

variable [CompactSpace X] {u v : Form a ⊤ n}

omit [FiniteDimensional ℝ E] [T2Space X] [CompactSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem support_present {S : Set X} (hs : IsCompact S) (ht : S ⊆ (a.chart x).target)
    (hu : tsupport u.val ⊆ S) : tsupport (present x u) ⊆ (a.chart x).symm '' S := by
  refine closure_minimal ?_ (hs.image_of_continuousOn
    ((a.chart x).symm.continuousOn.mono ht)).isClosed
  intro z hz
  have hm : z ∈ (a.chart x).source := by_contra fun hh => hz (present_zero u hh)
  exact ⟨_,hu (by_contra fun h => hz (present_vanish u h)),(a.chart x).left_inv hm⟩

omit [FiniteDimensional ℝ E] [T2Space X] [MeasurableSpace E] [BorelSpace E] in
theorem test_present (hu : tsupport u.val ⊆ (a.chart x).target) : Test (present x u) :=
  ⟨smooth_present hu,(compact_present hu).1⟩

omit [FiniteDimensional ℝ E] [T2Space X] [CompactSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem present_sub (x : X) (u v : Form a ⊤ n) :
    present x (u - v) = present x u - present x v := by
  funext z
  by_cases hz : z ∈ (a.chart x).source
  · rw [Pi.sub_apply,present_mem _ hz,present_mem _ hz,present_mem _ hz]
    rfl
  rw [Pi.sub_apply,present_zero _ hz,present_zero _ hz,present_zero _ hz,sub_zero]

end Smoothing

end
end ConjectureE.GeometricCohomology.Jet
