import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Topology.Category.TopCat.Basic

/-! # Smooth forms on parametrized manifolds -/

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

abbrev Alt (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  E [⋀^Fin n]→L[ℝ] ℝ

abbrev pull (f : E → F) (w : F → Alt F n) (x : E) : Alt E n :=
  (w (f x)).compContinuousLinearMap (fderiv ℝ f x)

/-- A family of local parametrizations, one per point. We place no condition
on the origin in the space of parameters. -/
structure Atlas (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : TopCat.{0}) where
  chart : X → OpenPartialHomeomorph E X
  mem : ∀ x, x ∈ (chart x).target
  smooth : ∀ x y z, z ∈ (chart x).source → chart x z ∈ (chart y).target →
    ContDiffAt ℝ ∞ ((chart y).symm ∘ chart x) z

variable (a : Atlas E X) {U V : Opens X}

namespace Atlas

abbrev transition (x y : X) := (a.chart y).symm ∘ a.chart x

abbrev centre (x : X) := (a.chart x).symm x

theorem centre_mem (x : X) : a.centre x ∈ (a.chart x).source :=
  (a.chart x).map_target (a.mem x)

theorem chart_centre (x : X) : a.chart x (a.centre x) = x :=
  (a.chart x).right_inv (a.mem x)

theorem transition_refl (x : X) (z : E) (hz : z ∈ (a.chart x).source) :
    a.transition x x =ᶠ[𝓝 z] id :=
  ((a.chart x).open_source.eventually_mem hz).mono fun _ ht => (a.chart x).left_inv ht

/-- Each value is represented in the frame of the chart chosen at that
point. This is the expression in one fixed chart near a given point. -/
abbrev inChart (w : X → Alt E n) (x : X) (z : E) : Alt E n :=
  (w (a.chart x z)).compContinuousLinearMap
    (fderiv ℝ (a.transition x (a.chart x z)) z)

theorem inChart_centre (w : X → Alt E n) (x : X) :
    a.inChart w x (a.centre x) = w x := by
  rw [inChart,a.chart_centre,(a.transition_refl x _ (a.centre_mem x)).fderiv_eq,fderiv_id]
  rfl

theorem inChart_zero (n : ℕ) (x : X) :
    a.inChart (0 : X → Alt E n) x = 0 := rfl

end Atlas

/-- Smooth forms on an open set. Values off the open set are defined
to be zero, so a restriction can be represented by an indicator. -/
def Form (a : Atlas E X) (U : Opens X) (n : ℕ) : Submodule ℝ (X → Alt E n) where
  carrier := {w | (∀ x ∉ U, w x = 0) ∧ ∀ x z, z ∈ (a.chart x).source → a.chart x z ∈ U →
    ContDiffAt ℝ ∞ (a.inChart w x) z}
  zero_mem' := ⟨fun _ _ => rfl,fun _ _ _ _ => contDiffAt_const (c := (0 : Alt E n))⟩
  add_mem' := by
    rintro u v ⟨hu,hu'⟩ ⟨hv,hv'⟩
    exact ⟨fun x hx => by rw [Pi.add_apply,hu x hx,hv x hx,add_zero],
      fun x z hz h => (hu' x z hz h).add (hv' x z hz h)⟩
  smul_mem' := by
    rintro c u ⟨hu,hu'⟩
    exact ⟨fun x hx => by rw [Pi.smul_apply,hu x hx,smul_zero],
      fun x z hz h => (hu' x z hz h).const_smul c⟩

namespace Form

variable {a} (w : Form a U n)

theorem outside (x : X) (hx : x ∉ U) : w.val x = 0 := (And.left w.property) x hx

theorem smooth (x : X) {z : E} (hz : z ∈ (a.chart x).source) (hu : a.chart x z ∈ U) :
    ContDiffAt ℝ ∞ (a.inChart w.val x) z :=
  (And.right w.property) x z hz hu

theorem ext {u v : Form a U n} (h : ∀ x ∈ U, u.val x = v.val x) : u = v := by
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ U
  · exact h x hx
  rw [outside u x hx,outside v x hx]

end Form
end DeRham

end
end ConjectureE.GeometricCohomology
