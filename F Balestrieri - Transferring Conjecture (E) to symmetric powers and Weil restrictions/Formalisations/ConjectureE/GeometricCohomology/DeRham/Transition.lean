import ConjectureE.GeometricCohomology.DeRham.Forms

/-! # The exterior derivative in overlapping parametrizations -/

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

theorem smooth_two : minSmoothness ℝ 2 ≤ ∞ := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)

theorem smooth_ext {w : E → Alt E n} (hw : ContDiffAt ℝ ∞ w z) :
    ContDiffAt ℝ ∞ (extDeriv w) z := by
  let L : (E →L[ℝ] Alt E n) →L[ℝ] Alt E (n+1) :=
    ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ
  exact L.contDiff.contDiffAt.comp z (hw.fderiv_right (m := ∞) le_rfl)

namespace Atlas
variable (a)

theorem change_chart (hy : a.chart x z ∈ (a.chart y).target) :
    a.chart y (a.transition x y z) = a.chart x z :=
  (a.chart y).right_inv hy

theorem change_mem (hy : a.chart x z ∈ (a.chart y).target) :
    a.transition x y z ∈ (a.chart y).source :=
  (a.chart y).map_target hy

theorem transition_comp (t : X) (hx : z ∈ (a.chart x).source)
    (hy : a.chart x z ∈ (a.chart y).target) :
    a.transition y t ∘ a.transition x y =ᶠ[𝓝 z] a.transition x t := by
  filter_upwards [((a.chart x).continuousAt hx).preimage_mem_nhds
    ((a.chart y).open_target.mem_nhds hy)] with v hv
  exact congrArg (a.chart t).symm (a.change_chart hv)

theorem transition_derivative (hx : z ∈ (a.chart x).source)
    (hy : a.chart x z ∈ (a.chart y).target) {t : X} (ht : a.chart x z ∈ (a.chart t).target) :
    fderiv ℝ (a.transition x t) z =
      (fderiv ℝ (a.transition y t) (a.transition x y z)).comp
      (fderiv ℝ (a.transition x y) z) := by
  rw [← (a.transition_comp t hx hy).fderiv_eq]
  exact fderiv_comp _ ((a.smooth y t _ (a.change_mem hy)
    ((a.change_chart hy).symm ▸ ht)).differentiableAt (by simp))
    ((a.smooth x y _ hx hy).differentiableAt (by simp))

theorem inChart_change (w : X → Alt E n) (hx : z ∈ (a.chart x).source)
    (hy : a.chart x z ∈ (a.chart y).target) :
    a.inChart w x z = pull (a.transition x y) (a.inChart w y) z := by
  rw [inChart,pull,inChart,a.change_chart hy,a.transition_derivative hx hy (a.mem _)]
  rfl

theorem inChart_eventually (w : X → Alt E n) (hx : z ∈ (a.chart x).source)
    (hy : a.chart x z ∈ (a.chart y).target) :
    a.inChart w x =ᶠ[𝓝 z] pull (a.transition x y) (a.inChart w y) := by
  filter_upwards [(a.chart x).open_source.eventually_mem hx,
    ((a.chart x).continuousAt hx).preimage_mem_nhds ((a.chart y).open_target.mem_nhds hy)]
    with v hv hv' using a.inChart_change w hv hv'

end Atlas

theorem derivative_change (w : Form a U n) (hx : z ∈ (a.chart x).source)
    (hy : a.chart x z ∈ (a.chart y).target) (hu : a.chart x z ∈ U) :
    extDeriv (a.inChart w.val x) z =
      pull (a.transition x y) (extDeriv (a.inChart w.val y)) z := by
  rw [(a.inChart_eventually w.val hx hy).extDeriv_eq]
  exact extDeriv_pullback ((Form.smooth w y (a.change_mem hy)
    ((a.change_chart hy).symm ▸ hu)).differentiableAt (by simp))
    (a.smooth x y z hx hy) smooth_two

end DeRham

end
end ConjectureE.GeometricCohomology
