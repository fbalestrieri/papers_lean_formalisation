import ConjectureE.GeometricCohomology.DeRham.Differential

/-! # Restriction of smooth forms to open subsets -/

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

theorem indicator_mem (w : Form a U n) (h : V ≤ U) :
    (V : Set X).indicator w.val ∈ Form a V n := by
  refine ⟨fun _ ht => Set.indicator_of_notMem ht _,fun y z hz hv => ?_⟩
  apply (Form.smooth w y hz (h hv)).congr_of_eventuallyEq
  apply Form.congr hz
  exact (V.isOpen.eventually_mem hv).mono fun _ ht => Set.indicator_of_mem ht _

def res (a : Atlas E X) (h : V ≤ U) (n : ℕ) : Form a U n →ₗ[ℝ] Form a V n where
  toFun w := ⟨_,indicator_mem w h⟩
  map_add' u v := by
    apply Form.ext
    intro x hx
    change (V : Set X).indicator (u.val+v.val) x =
      (V : Set X).indicator u.val x + (V : Set X).indicator v.val x
    rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,Set.indicator_of_mem hx]
    rfl
  map_smul' c w := by
    apply Form.ext
    intro x hx
    change (V : Set X).indicator (c • w.val) x = c • (V : Set X).indicator w.val x
    rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx]
    rfl

theorem res_apply (w : Form a U n) (h : V ≤ U) (hx : x ∈ V) :
    (res a h n w).val x = w.val x := Set.indicator_of_mem hx _

theorem res_eventually (w : Form a U n) (h : V ≤ U) (hx : x ∈ V) :
    (res a h n w).val =ᶠ[𝓝 x] w.val :=
  (V.isOpen.eventually_mem hx).mono fun _ ht => res_apply w h ht

theorem res_d (w : Form a U n) (h : V ≤ U) :
    res a h (n+1) (d a U n w) = d a V n (res a h n w) := by
  apply Form.ext
  intro x hx
  rw [res_apply _ _ hx,d_apply _ (h hx),d_apply _ hx]
  have H := res_eventually w h hx
  rw [← a.chart_centre x] at H
  exact (Form.congr (a.centre_mem x) H).extDeriv_eq.symm

theorem res_trans (w : Form a U n) (h : V ≤ U) (g : W ≤ V) :
    res a g n (res a h n w) = res a (g.trans h) n w := by
  apply Form.ext
  intro x hx
  rw [res_apply _ _ hx,res_apply _ _ (g hx),res_apply _ _ hx]

end DeRham

end
end ConjectureE.GeometricCohomology
