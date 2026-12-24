import Transfer.WeilTupleEquiv

/-! # Evaluation of the Weil Brauer map

At every extension field the finite étale trace of evaluation is the
sum of corestrictions from the factors of the tensor product. This
applies in particular to the real, complex and finite completions.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.ProjectiveWeil ConjectureEGeometry.WeilAffine
open ConjectureEGeometry.WeilEvaluation
open ConjectureEGeometry.ZeroCycles (extensionProjection extensionStructure)
open ConjectureEGeometry.ZeroCycles.Localization (Factor FactorField)
namespace ConjectureE.Transfer.Weil
open Adelic Brauer Lifting Adelic.Arithmetic GeometricModels CompletionFactors
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra rightFactor

variable {k K L : Type} [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
  [Module.Finite k K] [Field L] [CharZero L] [Algebra k L]
  {ι σ : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k K)
  {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
  (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion j]

local notation "W" => structureMap b p (i := j)
local notation "ε" => ProjectiveWeil.evaluation b p (i := j)
local notation "J" => Factor k L K
local notation "B" => FactorField k L K
local notation "A" => TensorFactors.canonical k K L

omit [CharZero L] in
theorem summand_evaluation (t : RationalPoint (ZeroCycle.structureMap L W)) (i : J) :
    (A).summand i ≫ relativeMap K W (pointEquiv W L t).val (pointEquiv W L t).property ≫ ε =
      (localEquiv b p j t i).val ≫ ZeroCycle.projection (B i) p := by
  rw [TensorFactors.summand,Category.assoc,← Category.assoc _ _ ε,tensor_relative]
  exact localEquiv_eval b p j t i

theorem traceAtPoint (t : RationalPoint (ZeroCycle.structureMap L W)) (a : Br X) :
    brauerPullback (t.val ≫ ZeroCycle.projection L W) (ConjectureE.Weil.trace W ε a) =
      ∑ i : J, corestrict (K := L) (brauerPullback
        ((localEquiv b p j t i).val ≫ ZeroCycle.projection (B i) p) a) := by
  rw [(A).trace_tuple b p j]
  apply Finset.sum_congr rfl
  intro i _
  rw [← (A).tupleEquiv_eval b p j,summand_evaluation]

end
end ConjectureE.Transfer.Weil
