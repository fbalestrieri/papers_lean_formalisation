import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import ConjectureE.GeometricCohomology.DeRham.Orientation
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # The canonical orientation of a complex atlas -/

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

local notation "V" n:arg => Fin n → ℂ

def Atlas.Holomorphic (a : Atlas (V n) X) : Prop :=
  ∀ x y z, z ∈ (a.chart x).source → a.chart x z ∈ (a.chart y).target →
    DifferentiableAt ℂ (a.transition x y) z

theorem det_nonneg {f : (V n) → (V n)} {x : V n} (h : DifferentiableAt ℂ f x) :
    0 ≤ (fderiv ℝ f x).det := by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  change 0 ≤ LinearMap.det ((fderiv ℂ f x).toLinearMap.restrictScalars ℝ)
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_eq]
  exact Complex.normSq_nonneg _

theorem det_transition_ne {a : Atlas E X} {x y : X} {z : E}
    (hz : z ∈ (a.chart x).source) (hy : a.chart x z ∈ (a.chart y).target) :
    (fderiv ℝ (a.transition x y) z).det ≠ 0 := by
  let L := fderiv ℝ (a.transition y x) (a.transition x y z)
  let M := fderiv ℝ (a.transition x y) z
  have he : L.toLinearMap.comp M.toLinearMap = LinearMap.id := by
    have H := (a.transition_derivative hz hy ((a.chart x).map_source hz)).symm
    rw [(a.transition_refl x z hz).fderiv_eq,fderiv_id] at H
    exact congrArg ContinuousLinearMap.toLinearMap H
  have hd := congrArg LinearMap.det he
  rw [LinearMap.det_comp,LinearMap.det_id] at hd
  exact right_ne_zero_of_mul_eq_one hd

theorem Atlas.Holomorphic.oriented {a : Atlas (V n) X} (h : a.Holomorphic) : a.Oriented :=
  fun x y z hz hy => lt_of_le_of_ne (det_nonneg (h x y z hz hy)) (det_transition_ne hz hy).symm

end DeRham

end
end ConjectureE.GeometricCohomology
