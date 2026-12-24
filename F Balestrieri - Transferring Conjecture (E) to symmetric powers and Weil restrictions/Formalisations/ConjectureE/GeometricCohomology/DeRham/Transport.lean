import ConjectureE.GeometricCohomology.DeRham.Differential
import ConjectureE.GeometricCohomology.DeRham.Coordinates

/-! # Transport of a form from one chart -/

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

def transport (a : Atlas E X) (x : X) (U : Opens X) (f : E → Alt E n) : X → Alt E n :=
  (U : Set X).indicator fun y => pull (a.transition y x) f (a.centre y)

theorem transport_value {f : E → Alt E n} (hx : z ∈ (a.chart y).source)
    (ht : a.chart y z ∈ (a.chart x).target) (hu : a.chart y z ∈ U) :
    a.inChart (transport a x U f) y z = pull (a.transition y x) f z := by
  let t := a.chart y z
  have hc : a.transition t x (a.centre t) = a.transition y x z := by
    exact (a.transition_comp x hx (a.mem _)).self_of_nhds
  rw [Atlas.inChart,transport,Set.indicator_of_mem hu,pull,hc,pull,
    a.transition_derivative hx (a.mem t) ht]
  rfl

theorem transport_chart {f : E → Alt E n} (hx : z ∈ (a.chart x).source)
    (hu : a.chart x z ∈ U) : a.inChart (transport a x U f) x z = f z := by
  rw [transport_value hx ((a.chart x).map_source hx) hu,pull,
    (a.transition_refl x z hx).fderiv_eq,fderiv_id,
    (a.transition_refl x z hx).self_of_nhds]
  rfl

theorem transport_mem [FiniteDimensional ℝ E] {f : E → Alt E n} (ht : (U : Set X) ⊆ (a.chart x).target)
    (hf : ∀ t ∈ (a.chart x).source, a.chart x t ∈ U → ContDiffAt ℝ ∞ f t) :
    transport a x U f ∈ Form a U n := by
  refine ⟨fun _ h => Set.indicator_of_notMem h _,fun y z hz hu => ?_⟩
  have hg := hf _ (a.change_mem (ht hu)) ((a.change_chart (ht hu)).symm ▸ hu)
  exact (smooth_pull hg (a.smooth y x z hz (ht hu))).congr_of_eventuallyEq
    ((Form.near hz hu).mono fun _ hv => transport_value hv.1 (ht hv.2) hv.2)

theorem chart_ext {u v : Form a U n} (ht : (U : Set X) ⊆ (a.chart x).target)
    (h : ∀ z ∈ (a.chart x).source, a.chart x z ∈ U →
      a.inChart u.val x z = a.inChart v.val x z) : u = v := by
  apply Form.ext
  intro y hy
  have hu : a.chart y (a.centre y) ∈ U := (a.chart_centre y).symm ▸ hy
  have hg := h _ (a.change_mem (ht hu)) ((a.change_chart (ht hu)).symm ▸ hu)
  rw [← a.inChart_centre u.val y,← a.inChart_centre v.val y,
    a.inChart_change _ (a.centre_mem y) (ht hu),a.inChart_change _ (a.centre_mem y) (ht hu),
    pull,pull,hg]

end DeRham

end
end ConjectureE.GeometricCohomology
