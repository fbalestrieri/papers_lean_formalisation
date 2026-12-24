import ConjectureE.FinitePlaces.RecognizeCompletion
import ConjectureE.TensorFactors.TensorFactors
import ConjectureEGeometry.WeilNamedCompletions

/-! # The finite local tensor product, indexed by actual places

Both directions of the correspondence are needed to prescribe all
components of a point on a Weil restriction.
-/

open ConjectureEGeometry ProjectiveWeil ZeroCycles.Localization NumberField
open scoped TensorProduct
namespace ConjectureE.FinitePlaces
noncomputable section

variable {k : Type} [Field k] [NumberField k] (K : Type) [Field K] [NumberField K]
  [Algebra k K] (v : FinitePlace k)

abbrev Above := { w : FinitePlace K // Over w v }

local notation "F" => Completion v
local notation "J" => Above K v

instance aboveAlgebra (w : J) : Algebra F (Completion w.val) := overAlgebra w.property
instance aboveScalars (w : J) : IsScalarTower k F (Completion w.val) := completionScalars w.property
instance aboveContinuous (w : J) : ContinuousSMul F (Completion w.val) :=
  overContinuous w.property

def projection (w : J) : F ⊗[k] K →ₐ[F] Completion w.val :=
  finiteProjection v.maximalIdeal w.val.maximalIdeal

theorem projection_surjective (w : J) : Function.Surjective (projection K v w) :=
  finiteProjection_surjective v.maximalIdeal w.val.maximalIdeal

theorem projection_right (w : J) (x : K) :
    projection K v w (1 ⊗ₜ x) = algebraMap K (Completion w.val) x := by
  simp [projection, finiteProjection, Algebra.algHom]

def named : J → Factor k F K :=
  TensorFactors.factor (projection K v) (projection_surjective K v)

theorem named_injective : Function.Injective (named K v) := by
  apply TensorFactors.factor_injective
  intro i j e he
  letI := nontriviallyNormed v
  haveI : Module.Finite F (Completion i.val) :=
    Module.Finite.of_surjective (projection K v i).toLinearMap (projection_surjective K v i)
  apply Subtype.ext
  apply unique_completion e.toRingHom e.toLinearMap.continuous_of_finiteDimensional
  intro x
  simpa only [projection_right] using he x

theorem named_surjective : Function.Surjective (named K v) := by
  apply TensorFactors.factor_surjective
  intro E _ _ _ φ hφ
  obtain ⟨w, hw, e, he⟩ := exists_completion v φ hφ
  refine ⟨⟨w,hw⟩, e, fun x => ?_⟩
  rw [projection_right]
  exact he x

instance finiteAbove : Finite (Above K v) := Finite.of_injective _ (named_injective K v)

end
end ConjectureE.FinitePlaces
