import ConjectureE.GeometricCohomology.DeRham.ComplexBasis
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # The angular one-form and the Hermitian product on complex coordinate spaces -/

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

def angular (z : ℂ) : Alt ℂ 1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)
    (Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ z⁻¹))

theorem angular_apply (z : ℂ) (v : Fin 1 → ℂ) : angular z v = (v 0 / z).im := by
  rw [div_eq_mul_inv,mul_comm]
  rfl

theorem angular_smooth {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ angular z := by
  refine smooth_alt (fun v => ?_)
  simp only [angular_apply,div_eq_mul_inv]
  exact Complex.imCLM.contDiff.contDiffAt.comp z
    (contDiffAt_const.mul (contDiffAt_id.inv hz))

theorem extDeriv_one {w : E → Alt E 1} {x : E} (h : ContDiffAt ℝ ∞ w x) (v : Fin 2 → E) :
    extDeriv w x v = (fderiv ℝ (fun x => w x ((0 : Fin 2).removeNth v)) x) (v 0) -
      (fderiv ℝ (fun x => w x ((1 : Fin 2).removeNth v)) x) (v 1) := by
  rw [extDeriv_apply (h.differentiableAt (by simp)), Fin.sum_univ_two]
  simp [sub_eq_add_neg]

theorem angular_deriv {z : ℂ} (hz : z ≠ 0) (v u : ℂ) :
    fderiv ℝ (fun x => (v/x).im) z u = (u * (-v / z ^ 2)).im := by
  have hd : HasDerivAt (fun x => v / x) (-v / z ^ 2) z := by
    simpa using ((hasDerivAt_const z v).div (hasDerivAt_id z) hz)
  have he := Complex.imCLM.hasFDerivAt.comp z (hd.hasFDerivAt.restrictScalars ℝ)
  change fderiv ℝ (Complex.imCLM ∘ (fun x => v / x)) z u = _
  rw [he.fderiv]
  rfl

theorem angular_closed {z : ℂ} (hz : z ≠ 0) : extDeriv angular z = 0 := by
  ext v
  rw [extDeriv_one (angular_smooth hz)]
  simp only [angular_apply,angular_deriv hz,Fin.removeNth,
    show (0 : Fin 2).succAbove 0 = 1 from rfl,show (1 : Fin 2).succAbove 0 = 0 from rfl]
  change _ - _ = (0 : ℝ)
  rw [sub_eq_zero]
  congr 1
  ring

end Projective
end DeRham

end
end ConjectureE.GeometricCohomology
