import ConjectureE.GeometricCohomology.DeRham.Scaling
import Mathlib.Topology.Sheaves.Presheaf

/-! # Independence of the curvature from a homogeneous lift -/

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

namespace Projective
open scoped ComplexConjugate

variable [FiniteDimensional ℝ E] {z : E} {Z : E → V n} {g : E → ℂ}

omit [FiniteDimensional ℝ E] in
theorem differentiable_near {f : E → F} (h : ContDiffAt ℝ ∞ f z) :
    ∀ᶠ u in 𝓝 z, DifferentiableAt ℝ f u :=
  ((h.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono fun _ hv =>
    hv.differentiableAt one_ne_zero

theorem curvature_scale (hZ : ContDiffAt ℝ ∞ Z z) (hg : ContDiffAt ℝ ∞ g z)
    (hz : Z z ≠ 0) (ha : g z ≠ 0) :
    pull (g • Z) curvature z = pull Z curvature z := by
  have he : pull (g • Z) primitive =ᶠ[𝓝 z] pull Z primitive + pull g angular := by
    filter_upwards [differentiable_near hZ,differentiable_near hg,
      hZ.continuousAt.eventually_ne hz,hg.continuousAt.eventually_ne ha] with u hu hv hu' hv'
    exact primitive_change hu hv hu' hv'
  have hf : (g • Z) z ≠ 0 := smul_ne_zero ha hz
  have hf' : ContDiffAt ℝ ∞ (g • Z) z := hg.smul hZ
  change pull (g • Z) (extDeriv primitive) z = pull Z (extDeriv primitive) z
  rw [← differentiate_pull (primitive_smooth hf) hf',he.extDeriv_eq,
    extDeriv_add ((smooth_pull (primitive_smooth hz) hZ).differentiableAt (by simp))
      ((smooth_pull (angular_smooth ha) hg).differentiableAt (by simp)),
    angular_pull_closed hg ha,add_zero,differentiate_pull (primitive_smooth hz) hZ]

omit [FiniteDimensional ℝ E] in
theorem pull_congr {f f' : E → F} (h : f =ᶠ[𝓝 z] f') (w : F → Alt F n) :
    pull f w z = pull f' w z := by
  simp only [pull,h.eq_of_nhds,h.fderiv_eq]

theorem curvature_change {Z' : E → V n} (hZ : ContDiffAt ℝ ∞ Z z)
    (hg : ContDiffAt ℝ ∞ g z) (hz : Z z ≠ 0) (ha : g z ≠ 0)
    (he : Z' =ᶠ[𝓝 z] g • Z) :
    pull Z' curvature z = pull Z curvature z :=
  (pull_congr he curvature).trans (curvature_scale hZ hg hz ha)

end Projective
end DeRham

end
end ConjectureE.GeometricCohomology
