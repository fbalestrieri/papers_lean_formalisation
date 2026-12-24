import ConjectureE.GeometricCohomology.DeRham.Poincare

/-! # Locally constant functions and zero-forms -/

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

open Metric ContinuousAlternatingMap

abbrev scalar (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : ℝ ≃ₗᵢ[ℝ] Alt E 0 :=
  constOfIsEmptyLIE ℝ E ℝ (Fin 0)

def value (w : Form a U 0) (x : X) := (scalar E).symm (w.val x)

theorem scalar_value (w : Form a U 0) (x : X) : scalar E (value w x) = w.val x :=
  (scalar E).apply_symm_apply _

theorem scalar_pull (f : F →L[ℝ] E) (r : ℝ) :
    (scalar E r).compContinuousLinearMap f = scalar F r := rfl

theorem inChart_zero_form (w : Form a U 0) (x : X) :
    a.inChart w.val x = fun z => scalar E (value w (a.chart x z)) := by
  funext z
  rw [Atlas.inChart,← scalar_value w (a.chart x z),scalar_pull]

theorem smooth_value (w : Form a U 0) (hx : z ∈ (a.chart x).source) (hu : a.chart x z ∈ U) :
    ContDiffAt ℝ ∞ (fun t => value w (a.chart x t)) z := by
  have hw := ((scalar E).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
    (n := ∞)).contDiffAt.comp z (Form.smooth w x hx hu)
  rw [inChart_zero_form] at hw
  exact hw.congr_of_eventuallyEq <| Eventually.of_forall fun _ =>
    ((scalar E).symm_apply_apply _).symm

theorem value_derivative (w : Form a U 0) (hw : d a U 0 w = 0)
    (hx : z ∈ (a.chart x).source) (hu : a.chart x z ∈ U) :
    fderiv ℝ (fun t => value w (a.chart x t)) z = 0 := by
  have H : extDeriv (a.inChart w.val x) z = 0 := by
    rw [← d_chart w hx hu,hw]
    rfl
  rw [inChart_zero_form] at H
  change extDeriv (fun t => constOfIsEmpty ℝ E (Fin 0) (value w (a.chart x t))) z = 0 at H
  rw [extDeriv_constOfIsEmpty] at H
  exact (ofSubsingleton ℝ E ℝ (0 : Fin 1)).injective
    H

theorem locally_constant (w : Form a U 0) (hw : d a U 0 w = 0) (hx : x ∈ U) :
    ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ ∀ y ∈ V, value w y = value w x := by
  obtain ⟨V,hV,h,r,hr,ht,he⟩ := local_ball a hx
  let f := fun t => value w (a.chart x t)
  let S := ball (a.centre x) r
  have hf : DifferentiableOn ℝ f S := fun z hz =>
    ((smooth_value w ((he z).mp hz).1 (h ((he z).mp hz).2)).differentiableAt
      (by simp)).differentiableWithinAt
  have hc : Set.EqOn (fderiv ℝ f) 0 S :=
    fun z hz => value_derivative w hw ((he z).mp hz).1 (h ((he z).mp hz).2)
  refine ⟨V,hV,h,fun y hy => ?_⟩
  have hy' : (a.chart x).symm y ∈ S := (he _).mpr ⟨(a.chart x).map_target (ht hy),
    ((a.chart x).right_inv (ht hy)).symm ▸ hy⟩
  have H := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
    hf hc hy' (mem_ball_self hr)
  dsimp only [f] at H
  rwa [(a.chart x).right_inv (ht hy),a.chart_centre] at H

end DeRham

end
end ConjectureE.GeometricCohomology
