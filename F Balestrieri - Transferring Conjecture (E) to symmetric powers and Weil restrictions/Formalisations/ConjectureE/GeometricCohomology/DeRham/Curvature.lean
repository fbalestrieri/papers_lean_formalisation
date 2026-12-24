import ConjectureE.GeometricCohomology.DeRham.Primitive

/-! # Positivity and complex invariance of the horizontal curvature -/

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

def curvature : (V n) → Alt (V n) 2 := extDeriv primitive

theorem curvature_apply {z : V n} (hz : z ≠ 0) (u v : V n) :
    curvature z ![u,v] = 2 * ((hermitian u v).im -
      (conj (hermitian z u) * hermitian z v).im / len z) / len z := by
  rw [curvature,extDeriv_one (primitive_smooth hz)]
  simp only [primitive_apply,primitive_deriv hz,Fin.removeNth,
    show (0 : Fin 2).succAbove 0 = 1 from rfl,show (1 : Fin 2).succAbove 0 = 0 from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hermitian_symm u v]
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem curvature_I {z : V n} (hz : z ≠ 0) (u v : V n) :
    curvature z ![Complex.I • u,Complex.I • v] = curvature z ![u,v] := by
  rw [curvature_apply hz,curvature_apply hz,hermitian_smul,hermitian_smul_left,
    hermitian_smul,hermitian_smul,map_mul,Complex.conj_I]
  simp [← mul_assoc,Complex.I_mul_I,mul_comm _ Complex.I,mul_left_comm _ Complex.I]

theorem curvature_pos {z u : V n} (hz : z ≠ 0) (hu : ∀ c : ℂ, u ≠ c • z) :
    0 < curvature z ![u,Complex.I • u] := by
  rw [curvature_apply hz,hermitian_smul,hermitian_smul,hermitian_self,
    mul_left_comm, Complex.conj_mul']
  simpa [← Complex.ofReal_pow,Complex.normSq_eq_norm_sq] using div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (transverse_pos hz hu))
    (len_pos hz)

end Projective
end DeRham

end
end ConjectureE.GeometricCohomology
