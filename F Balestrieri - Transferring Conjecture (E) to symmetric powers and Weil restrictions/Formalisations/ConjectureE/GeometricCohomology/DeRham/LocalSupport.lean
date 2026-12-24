import ConjectureE.GeometricCohomology.DeRham.Cutoff

/-! # Forms supported in a chart and their representatives -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace DeRham

open Filter Topology TopologicalSpace CategoryTheory Module
open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {X Y Z : TopCat.{0}} {n m : ℕ}

variable {a : Atlas E X} {U V W : Opens X} {x y : X} {z : E}

open Metric
variable [FiniteDimensional ℝ E]

open Set

variable [CompactSpace X]

def part (b : Partition a) (i : X) (w : Form a U n) : Form a U n :=
  ⟨_,(b.smooth i).act w⟩

omit [FiniteDimensional ℝ E] [CompactSpace X] in
theorem part_value (b : Partition a) (i : X) (w : Form a U n) (x : X) :
    (part b i w).val x = b.f i x • w.val x := rfl

omit [FiniteDimensional ℝ E] [CompactSpace X] in
theorem support_part (b : Partition a) (i : X) (w : Form a U n) :
    tsupport (part b i w).val ⊆ tsupport (b.f i) :=
  closure_mono fun x h e => h (by rw [part_value,e,zero_smul])

omit [FiniteDimensional ℝ E] [CompactSpace X] in
theorem support_part_right (b : Partition a) (i : X) (w : Form a U n) :
    tsupport (part b i w).val ⊆ tsupport w.val :=
  closure_mono fun x h e => h (by rw [part_value,e,smul_zero])

omit [FiniteDimensional ℝ E] [CompactSpace X] in
theorem support_d (w : Form a ⊤ n) : tsupport (d a ⊤ n w).val ⊆ tsupport w.val := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra ht
  have he := notMem_tsupport_iff_eventuallyEq.mp ht
  rw [← a.chart_centre x] at he
  apply hx
  rw [d_apply w (show x ∈ (⊤ : Opens X) from trivial),
    (Form.congr (a.centre_mem x) he).extDeriv_eq,Atlas.inChart_zero]
  simp [extDeriv]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ)

def present (x : X) (w : Form a ⊤ n) : E → Alt E n :=
  (a.chart x).source.indicator (a.inChart w.val x)

omit [FiniteDimensional ℝ E] [CompactSpace X] in
theorem present_mem (w : Form a ⊤ n) (hz : z ∈ (a.chart x).source) :
    present x w z = a.inChart w.val x z :=
  indicator_of_mem hz _

omit [FiniteDimensional ℝ E] [CompactSpace X] in
theorem present_near (w : Form a ⊤ n) (hz : z ∈ (a.chart x).source) :
    present x w =ᶠ[𝓝 z] a.inChart w.val x :=
  ((a.chart x).open_source.eventually_mem hz).mono fun _ ht => present_mem w ht

omit [FiniteDimensional ℝ E] [CompactSpace X] in
theorem present_zero (w : Form a ⊤ n) (hz : z ∉ (a.chart x).source) :
    present x w z = 0 := indicator_of_notMem hz _

omit [FiniteDimensional ℝ E] [CompactSpace X] in
theorem present_vanish (w : Form a ⊤ n) (hz : a.chart x z ∉ tsupport w.val) :
    present x w z = 0 := by
  by_cases h : z ∈ (a.chart x).source
  · rw [present_mem w h,Atlas.inChart,image_eq_zero_of_notMem_tsupport hz]
    rfl
  exact present_zero w h

omit [FiniteDimensional ℝ E] in
theorem compact_present {w : Form a ⊤ n} (hw : tsupport w.val ⊆ (a.chart x).target) :
    HasCompactSupport (present x w) ∧ tsupport (present x w) ⊆ (a.chart x).source := by
  have hc := (isClosed_tsupport w.val).isCompact.image_of_continuousOn
    ((a.chart x).symm.continuousOn.mono hw)
  have he : tsupport (present x w) ⊆ (a.chart x).symm '' tsupport w.val := by
    refine closure_minimal ?_ hc.isClosed
    intro z hz
    have hm : z ∈ (a.chart x).source := by_contra fun ht => hz (present_zero w ht)
    exact ⟨_,by_contra fun ht => hz (present_vanish w ht),(a.chart x).left_inv hm⟩
  exact ⟨hc.of_isClosed_subset (isClosed_tsupport _) he,
    he.trans (image_subset_iff.mpr fun _ hy => (a.chart x).map_target (hw hy))⟩

omit [FiniteDimensional ℝ E] in
theorem smooth_present {w : Form a ⊤ n} (hw : tsupport w.val ⊆ (a.chart x).target) :
    ContDiff ℝ ∞ (present x w) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ (a.chart x).source
  · exact (Form.smooth w x hz trivial).congr_of_eventuallyEq (present_near w hz)
  exact (contDiffAt_const (c := (0 : Alt E n))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp (fun h => hz ((compact_present hw).2 h)))

omit [FiniteDimensional ℝ E] in
theorem present_d {w : Form a ⊤ n} (hw : tsupport w.val ⊆ (a.chart x).target) :
    present x (d a ⊤ n w) = extDeriv (present x w) := by
  funext z
  by_cases hz : z ∈ (a.chart x).source
  · rw [present_mem _ hz,d_chart w hz trivial,(present_near w hz).extDeriv_eq]
  rw [present_zero _ hz,(notMem_tsupport_iff_eventuallyEq.mp
    (show z ∉ tsupport (present x w) from fun h => hz ((compact_present hw).2 h))).extDeriv_eq]
  simp [extDeriv]
  exact (map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ)).symm

end DeRham

end
end ConjectureE.GeometricCohomology
