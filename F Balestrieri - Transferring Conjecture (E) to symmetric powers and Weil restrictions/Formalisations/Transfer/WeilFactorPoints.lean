import Transfer.WeilFactor
import ConjectureEGeometry.WeilLocalFactors

/-! # The point represented by the collection of points on the tensor factors -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.ProjectiveWeil ConjectureEGeometry.WeilAffine
open ConjectureEGeometry.ZeroCycles.Localization (Factor FactorField)
noncomputable section

namespace ConjectureE.Transfer.Weil

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 85000
attribute [local instance] MvPolynomial.gradedAlgebra rightFactor

open ZeroCycle (toBase)
variable {k K L : Type} [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
  [Module.Finite k K] [Field L] [Algebra k L] {Y : Scheme.{0}} (q : Y ⟶ Spec (.of k))

/-- Sections on a base change are the corresponding field-valued points. -/
def pointEquiv (L : Type) [Field L] [Algebra k L] :
    RationalPoint (ZeroCycle.structureMap L q) ≃ Points q L :=
  (basePoints q (toBase k L) (𝟙 _)).trans (retag (Category.id_comp _) q)

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k K)
  {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
  (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion j]

local notation "W" => structureMap b p (i := j)
local notation "J" => Factor k L K
local notation "B" => FactorField k L K

omit [CharZero K] in
theorem factorStructure_eq (i : J) : factorStructure i = toBase K (B i) := by
  unfold factorStructure factorInclusion scalarMap toBase
  rw [← Spec.map_comp]
  rfl

/-- The bijection on rational points, with the original projective counit. -/
def localEquiv : RationalPoint (ZeroCycle.structureMap L W) ≃
    (∀ i : J, RationalPoint (ZeroCycle.structureMap (B i) p)) :=
  (pointEquiv W L).trans <| (fieldFactorPoints p b (i := j)).trans <|
    Equiv.piCongrRight fun i =>
      (retag (factorStructure_eq i) p).trans (pointEquiv p (B i)).symm

/-- Equation for each component on a tuple of local points. -/
theorem localEquiv_eval (t : RationalPoint (ZeroCycle.structureMap L W)) (i : J) :
    factorInclusion i ≫ tensorTest (K := K) (pointEquiv W L t) ≫ evaluation b p (i := j) =
      (localEquiv b p j t i).val ≫ ZeroCycle.projection (B i) p := by
  exact (pullback.lift_fst ..).symm

/-- The point t in Proposition 4.2 associated to the points over all factors. -/
def localPoint (x : ∀ i : J, RationalPoint (ZeroCycle.structureMap (B i) p)) :
    RationalPoint (ZeroCycle.structureMap L W) :=
  (localEquiv b p j).symm x

theorem localPoint_eval (x : ∀ i : J, RationalPoint (ZeroCycle.structureMap (B i) p)) (i : J) :
    factorInclusion i ≫ tensorTest (K := K) (pointEquiv W L (localPoint b p j x)) ≫
      evaluation b p (i := j) = (x i).val ≫ ZeroCycle.projection (B i) p := by
  rw [localEquiv_eval,localPoint,Equiv.apply_symm_apply]

end ConjectureE.Transfer.Weil
