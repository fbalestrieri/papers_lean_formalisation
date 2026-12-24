import ConjectureE.GeometricCohomology.DeRham.Hermitian

/-! # Curvature in homogeneous coordinates -/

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

def primitive (z : V n) : Alt (V n) 1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (V n) ℝ (0 : Fin 1)
    ((len z)⁻¹ • Complex.imCLM.comp (productL z))

theorem primitive_apply (z : V n) (v : Fin 1 → V n) :
    primitive z v = (hermitian z (v 0)).im / len z := by
  rw [← productL_apply,div_eq_mul_inv,mul_comm]
  rfl

theorem len_smooth (z : V n) : ContDiffAt ℝ ∞ len z := by
  have he : (len : (V n) → ℝ) = Complex.reCLM ∘ (fun u => productL u (id u)) := by
    funext u
    rw [Function.comp_apply,productL_apply]
    rfl
  rw [he]
  exact Complex.reCLM.contDiff.contDiffAt.comp z
    ((productL (n := n)).contDiff.contDiffAt.clm_apply contDiffAt_id)

theorem primitive_smooth {z : V n} (hz : z ≠ 0) : ContDiffAt ℝ ∞ primitive z := by
  refine smooth_alt (fun v => ?_)
  simp only [primitive_apply,← productL_apply]
  exact (Complex.imCLM.contDiff.contDiffAt.comp z
    (productL.contDiff.contDiffAt.clm_apply contDiffAt_const)).div
    (len_smooth z) (len_pos hz).ne'

theorem len_deriv (z u : V n) : fderiv ℝ len z u = 2 * (hermitian z u).re := by
  have hd := Complex.reCLM.hasFDerivAt.comp z
    (productL.hasFDerivAt.clm_apply (hasFDerivAt_id z))
  have he : (len : (V n) → ℝ) = Complex.reCLM ∘ (fun u => productL u (id u)) := by
    funext u
    rw [Function.comp_apply,productL_apply]
    rfl
  rw [he,hd.fderiv]
  change (productL z u + productL u z).re = _
  rw [productL_apply,productL_apply,hermitian_symm z u]
  simp [two_mul]

theorem primitive_deriv {z : V n} (hz : z ≠ 0) (v u : V n) :
    fderiv ℝ (fun x => (hermitian x v).im / len x) z u =
      (hermitian u v).im / len z - (hermitian z v).im * (2 * (hermitian z u).re) / (len z)^2 := by
  let ha := Complex.imCLM.comp (productL.flip v)
  have hc := (hasDerivAt_inv (len_pos hz).ne').comp_hasFDerivAt z
    ((len_smooth z).differentiableAt (by simp)).hasFDerivAt
  have he : (fun x => (hermitian x v).im / len x) =
      fun x => ha x * ((fun y : ℝ => y⁻¹) ∘ len) x := by
    funext x
    rw [← productL_apply,div_eq_mul_inv]
    rfl
  rw [he,(ha.hasFDerivAt.fun_mul hc).fderiv]
  change (productL z v).im * (-((len z)^2)⁻¹ * fderiv ℝ len z u)
    + (len z)⁻¹ * (productL u v).im = _
  rw [len_deriv,productL_apply,productL_apply]
  ring

end Projective
end DeRham

end
end ConjectureE.GeometricCohomology
