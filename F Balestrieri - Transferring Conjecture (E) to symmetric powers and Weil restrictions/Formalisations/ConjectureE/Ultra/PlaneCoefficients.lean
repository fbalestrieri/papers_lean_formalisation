import Mathlib.RingTheory.Derivation.MapCoeffs

/-! # Power-basis coordinates of a plane curve over an arbitrary field -/

open Filter Polynomial
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace Plane
section
variable {F R : Type} [CommRing F] [CommRing R] [Algebra F[X] R] (b : PowerBasis F[X] R)

abbrev base (F R : Type) [CommRing F] [CommRing R] [Algebra F[X] R] := algebraMap F[X] R
abbrev x (F R : Type) [CommRing F] [CommRing R] [Algebra F[X] R] := base F R X
abbrev coef (i : Fin b.dim) := b.basis.coord i

theorem expand (a : R) : ∑ i, base F R (coef b i a) * b.basis i = a := by
  simp only [base,coef,Module.Basis.coord_apply,← Algebra.smul_def,b.basis.sum_repr]

theorem coef_basis (i j : Fin b.dim) :
    coef b i (b.basis j) = if j = i then 1 else 0 := by
  rw [coef,Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]

theorem coef_mul_base (i : Fin b.dim) (P : F[X]) (a : R) :
    coef b i (base F R P * a) = P * coef b i a := by
  rw [base,← Algebra.smul_def,map_smul,smul_eq_mul]

section
variable [Nontrivial R]

abbrev firstIndex : Fin b.dim := ⟨0,b.dim_pos⟩

theorem coef_base (P : F[X]) : coef b (firstIndex b) (base F R P) = P := by
  have he : b.basis (firstIndex b) = 1 := by rw [b.coe_basis]; exact pow_zero _
  rw [← mul_one (base F R P),← he,coef_mul_base,coef_basis,if_pos rfl,mul_one]

end

end

end Plane
end
end ConjectureE.Ultra
