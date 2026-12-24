import ConjectureEGeometry.ConfigurationDegree

/-! # Base change of the norm of a finite free algebra

Multiplication by a scalar-extended element is the base change of its
multiplication map. Taking determinants gives the norm identity.
-/
open scoped TensorProduct
namespace ConjectureEGeometry.AffineNorm
noncomputable section
universe u v w

variable {R : Type u} [CommRing R] (B : Type v) [CommRing B] [Algebra R B]
variable {C : Type w} [CommRing C] [Algebra R C]

/-- Determinant of multiplication after scalar extension. -/
theorem norm_baseChange [Module.Free R B] [Module.Finite R B] (x : B) :
    Algebra.norm C (1 ⊗ₜ[R] x : C ⊗[R] B) = algebraMap R C (Algebra.norm R x) := by
  rw [Algebra.norm_apply, Algebra.norm_apply, ← Algebra.baseChange_lmul, LinearMap.det_baseChange]

end
end ConjectureEGeometry.AffineNorm
