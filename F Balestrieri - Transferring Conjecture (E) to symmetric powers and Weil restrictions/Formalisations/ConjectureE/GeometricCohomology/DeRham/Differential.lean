import ConjectureE.GeometricCohomology.DeRham.Transition

/-! # The de Rham differential -/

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

theorem Form.smoothAt (w : Form a U n) (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (a.inChart w.val x) (a.centre x) :=
  Form.smooth w x (a.centre_mem x) ((a.chart_centre x).symm ▸ hx)

theorem Form.congr {u v : X → Alt E n} (hx : z ∈ (a.chart x).source)
    (huv : u =ᶠ[𝓝 (a.chart x z)] v) :
    a.inChart u x =ᶠ[𝓝 z] a.inChart v x := by
  filter_upwards [((a.chart x).continuousAt hx).tendsto.eventually huv] with t ht
  rw [Atlas.inChart,ht]

theorem Form.near (hx : z ∈ (a.chart x).source) (hu : a.chart x z ∈ U) :
    ∀ᶠ v in 𝓝 z, v ∈ (a.chart x).source ∧ a.chart x v ∈ U :=
  ((a.chart x).open_source.eventually_mem hx).and
    (((a.chart x).continuousAt hx).tendsto.eventually (U.isOpen.eventually_mem hu))

def rawD (w : Form a U n) : X → Alt E (n+1) :=
  (U : Set X).indicator fun x => extDeriv (a.inChart w.val x) (a.centre x)

theorem rawD_chart (w : Form a U n) (hx : z ∈ (a.chart x).source)
    (hu : a.chart x z ∈ U) :
    a.inChart (rawD w) x z = extDeriv (a.inChart w.val x) z := by
  rw [derivative_change w hx (a.mem _) hu,Atlas.inChart,rawD,Set.indicator_of_mem hu]
  rfl

theorem rawD_eventually (w : Form a U n) (hx : z ∈ (a.chart x).source)
    (hu : a.chart x z ∈ U) :
    a.inChart (rawD w) x =ᶠ[𝓝 z] extDeriv (a.inChart w.val x) :=
  (Form.near hx hu).mono fun _ hv => rawD_chart w hv.1 hv.2

theorem rawD_mem (w : Form a U n) : rawD w ∈ Form a U (n+1) := by
  refine ⟨fun _ h => Set.indicator_of_notMem h _,fun x z hx hu => ?_⟩
  exact (smooth_ext (Form.smooth w x hx hu)).congr_of_eventuallyEq (rawD_eventually w hx hu)

theorem rawD_value (w : Form a U n) (hx : x ∈ U) :
    rawD w x = extDeriv (a.inChart w.val x) (a.centre x) :=
  Set.indicator_of_mem hx _

def d (a : Atlas E X) (U : Opens X) (n : ℕ) : Form a U n →ₗ[ℝ] Form a U (n+1) where
  toFun w := ⟨rawD w,rawD_mem w⟩
  map_add' u v := by
    apply Form.ext
    intro x hx
    change rawD (u+v) x = rawD u x + rawD v x
    rw [rawD_value _ hx,rawD_value _ hx,rawD_value _ hx]
    exact extDeriv_add ((Form.smoothAt u hx).differentiableAt (by simp))
      ((Form.smoothAt v hx).differentiableAt (by simp))
  map_smul' c w := by
    apply Form.ext
    intro x hx
    change rawD (c • w) x = c • rawD w x
    rw [rawD_value _ hx,rawD_value _ hx]
    exact extDeriv_smul c (a.inChart w.val x)

theorem d_apply (w : Form a U n) (hx : x ∈ U) :
    (d a U n w).val x = extDeriv (a.inChart w.val x) (a.centre x) :=
  rawD_value w hx

theorem d_chart (w : Form a U n) (hx : z ∈ (a.chart x).source)
    (hu : a.chart x z ∈ U) :
    a.inChart (d a U n w).val x z = extDeriv (a.inChart w.val x) z :=
  rawD_chart w hx hu

theorem d_eventually (w : Form a U n) (hx : z ∈ (a.chart x).source)
    (hu : a.chart x z ∈ U) :
    a.inChart (d a U n w).val x =ᶠ[𝓝 z] extDeriv (a.inChart w.val x) :=
  rawD_eventually w hx hu

theorem d_d (w : Form a U n) :
    d a U (n+1) (d a U n w) = 0 := by
  apply Form.ext
  intro x hx
  rw [d_apply _ hx,(d_eventually w (a.centre_mem x)
    ((a.chart_centre x).symm ▸ hx)).extDeriv_eq]
  exact extDeriv_extDeriv_apply (Form.smoothAt w hx) smooth_two

end DeRham

end
end ConjectureE.GeometricCohomology
