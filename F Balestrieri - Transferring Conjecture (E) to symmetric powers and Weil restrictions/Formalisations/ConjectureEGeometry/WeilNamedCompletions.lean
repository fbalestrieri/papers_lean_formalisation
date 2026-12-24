import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! # Tensor projections to completions at finite places

The projection has dense image because it contains the number field. Its image
is also closed by finite dimensionality, so the projection is surjective.
-/
open NumberField
open scoped TensorProduct Valued
namespace ConjectureEGeometry.ProjectiveWeil
noncomputable section
universe u
variable {k K : Type u} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

section Finite
open IsDedekindDomain
variable (v : HeightOneSpectrum (𝓞 k)) (w : HeightOneSpectrum (𝓞 K))
local notation "Kv" => v.adicCompletion k
local notation "Kw" => w.adicCompletion K
variable [Algebra (v.adicCompletion k) (w.adicCompletion K)] [ContinuousSMul (v.adicCompletion k) (w.adicCompletion K)]
  [IsScalarTower k (v.adicCompletion k) (w.adicCompletion K)]

def finiteProjection : Kv ⊗[k] K →ₐ[Kv] Kw :=
  Algebra.TensorProduct.lift (Algebra.ofId Kv _) (Algebra.algHom k K _) fun _ _ => mul_comm ..

/-- Each named finite completion is an actual field quotient of the tensor algebra. -/
theorem finiteProjection_surjective : Function.Surjective (finiteProjection v w) := by
  let φ := (finiteProjection v w).toLinearMap
  have dense : DenseRange φ := by
    apply (w.denseRange_algebraMap K).mono
    rintro _ ⟨l,rfl⟩
    exact ⟨1 ⊗ₜ l,by simp [φ,finiteProjection,Algebra.algHom]⟩
  change Function.Surjective φ
  have closed : IsClosed (Set.range φ) := φ.range.closed_of_finiteDimensional
  exact Set.range_eq_univ.mp (closed.closure_eq.symm.trans dense.closure_range)

end Finite
end
end ConjectureEGeometry.ProjectiveWeil
