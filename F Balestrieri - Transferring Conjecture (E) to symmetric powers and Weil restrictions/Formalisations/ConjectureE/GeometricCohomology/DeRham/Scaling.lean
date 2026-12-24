import ConjectureE.GeometricCohomology.DeRham.Curvature

/-! # Transformation under a change of homogeneous lift -/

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

theorem scale_hermitian {z : V n} {a : ℂ} (hz : z ≠ 0) (ha : a ≠ 0) (u : V n) (b : ℂ) :
    hermitian (a • z) (a • u + b • z) / hermitian (a • z) (a • z) =
      hermitian z u / hermitian z z + b / a := by
  have hn : hermitian z z ≠ 0 := (hermitian_self z).symm ▸
    Complex.ofReal_ne_zero.mpr (len_pos hz).ne'
  have hc : conj a ≠ 0 := (map_ne_zero _).mpr ha
  rw [hermitian_add,hermitian_smul,hermitian_smul,hermitian_smul,hermitian_smul_left,
    hermitian_smul_left]
  field_simp

theorem primitive_scale {z : V n} {a : ℂ} (hz : z ≠ 0) (ha : a ≠ 0)
    (u : V n) (b : ℂ) :
    (hermitian (a • z) (a • u + b • z)).im / len (a • z) =
      (hermitian z u).im / len z + (b/a).im := by
  have he := congrArg Complex.im (scale_hermitian hz ha u b)
  rw [hermitian_self,hermitian_self,Complex.add_im,Complex.div_ofReal_im,
    Complex.div_ofReal_im] at he
  exact he

theorem primitive_change {z : E} {Z : E → V n} {g : E → ℂ}
    (hZ : DifferentiableAt ℝ Z z) (hg : DifferentiableAt ℝ g z)
    (hz : Z z ≠ 0) (ha : g z ≠ 0) :
    pull (g • Z) primitive z = pull Z primitive z + pull g angular z := by
  ext u
  simp only [pull,ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,primitive_apply,angular_apply,
    Function.comp_apply,(hg.hasFDerivAt.smul hZ.hasFDerivAt).fderiv,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply]
  exact primitive_scale hz ha _ _

theorem differentiate_pull {z : E} {f : E → F} {w : F → Alt F n}
    (hw : ContDiffAt ℝ ∞ w (f z)) (hf : ContDiffAt ℝ ∞ f z) :
    extDeriv (pull f w) z = pull f (extDeriv w) z :=
  extDeriv_pullback (hw.differentiableAt (by simp)) hf smooth_two

theorem angular_pull_closed {z : E} {g : E → ℂ}
    (hg : ContDiffAt ℝ ∞ g z) (ha : g z ≠ 0) : extDeriv (pull g angular) z = 0 := by
  rw [differentiate_pull (angular_smooth ha) hg]
  ext u
  simp [pull,angular_closed ha]

end Projective
end DeRham

end
end ConjectureE.GeometricCohomology
