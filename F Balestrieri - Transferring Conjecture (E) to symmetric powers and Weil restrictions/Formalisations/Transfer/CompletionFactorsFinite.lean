import Transfer.CompletionFactorsBasic

/-! # The finite completions as the canonical field factors -/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ZeroCycles.Localization
open scoped TensorProduct
namespace ConjectureE.Transfer.CompletionFactors
open Adelic.Arithmetic Brauer
open FinitePlaces renaming Completion → CompAt
open FinitePlaces
noncomputable section

set_option synthInstance.maxHeartbeats 32000
set_option maxHeartbeats 650000

attribute [local instance] Weil.rightFactor
attribute [local instance high] FinitePlaces.nontriviallyNormed

variable {F : Type} [Field F] [NumberField F]
    (L : Type) [Field L] [NumberField L] [Algebra F L] (v : FinitePlace F)

theorem finite_named_compatible (w : Above L v) :
    Compatible L (.finite v) (named L v w) (.finite w.val) := by
  let K := CompAt v
  let W := CompAt w.val
  let j := named L v w
  let E := FactorField F K L j
  haveI : Module.Finite K W := Module.Finite.of_surjective
    (FinitePlaces.projection L v w).toLinearMap (projection_surjective L v w)
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let e : E ≃ₐ[K] W := Ideal.quotientKerAlgEquivOfSurjective (projection_surjective L v w)
  have h (x : L) : e.toRingEquiv (algebraMap L E x) = algebraMap L W x :=
    (Ideal.quotientKerAlgEquivOfSurjective_mk (projection_surjective L v w)
      ((1 : K) ⊗ₜ[F] x)).trans (projection_right L v w x)
  have hc : Continuous (algebraMap K W) := continuous_algebraMap K W
  refine ⟨AlgEquiv.ofRingEquiv h,?_,fun b => ?_⟩
  · change Continuous (fun a : K => e (algebraMap K E a))
    simpa only [e.commutes] using hc
  exact (congrArg (canonical F (.finite v)) (corestrict_equiv e b).symm).trans
    (finite_corestrict v w.val hc _)

def finiteIndex : Factor F (CompAt v) L ≃ Above L v :=
  (Equiv.ofBijective (named L v) ⟨named_injective L v,named_surjective L v⟩).symm

def finiteIdentification : Identification L (.finite v) where
  loc j := .finite (finiteIndex L v j).val
  inj _ _ he := (finiteIndex L v).injective (Subtype.ext (Place.finite.inj he))
  liesOver j := congrArg Place.finite ((over_iff _ _).mp (finiteIndex L v j).property)
  cover _ hw := by
    obtain ⟨w,rfl⟩ := finite_above hw
    exact ⟨(finiteIndex L v).symm w,by rw [Equiv.apply_symm_apply]⟩
  compatible j := by
    obtain ⟨w,rfl⟩ := named_surjective L v j
    have e : finiteIndex L v (named L v w) = w := (finiteIndex L v).apply_symm_apply w
    rw [e]
    exact finite_named_compatible L v w

end
end ConjectureE.Transfer.CompletionFactors
