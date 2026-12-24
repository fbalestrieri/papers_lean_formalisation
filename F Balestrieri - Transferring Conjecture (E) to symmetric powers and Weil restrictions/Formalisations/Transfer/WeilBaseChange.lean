import Transfer.WeilScalar

/-!
# Tensor factors and points in Lemma 4.1(iv)

Each field factor of L ⊗[k] K is a K-algebra via the right tensor inclusion.
For Ω extending L, an Ω-point on the base change to L corresponds to an
Ω-point of the original Weil restriction.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.ProjectiveWeil
open ConjectureE.Weil
open ConjectureEGeometry.ZeroCycles.Localization (Factor FactorField)
noncomputable section

namespace ConjectureE.Transfer.Weil

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000
set_option synthInstance.maxHeartbeats 35000
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k K L Ω : Type} [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
  [Module.Finite k K] [Field L] [CharZero L] [Algebra k L]
  [Field Ω] [Algebra k Ω] [Algebra L Ω] [IsScalarTower k L Ω] [IsAlgClosed Ω]
  {ι σ : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k K)
  {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
  (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion j]

open ZeroCycle (toBase)
local notation "W" => structureMap b p (i := j)
local notation "J" => Factor k L K
local notation "B" => FactorField k L K

/-- Use the K-algebra structure induced by projection to the given factor. -/
abbrev rightFactor (i : J) : Algebra K (B i) :=
  ((Ideal.Quotient.mk i.asIdeal).comp Algebra.TensorProduct.includeRight.toRingHom).toAlgebra
attribute [local instance] rightFactor

local instance factorCharZero (i : J) : CharZero (B i) :=
  charZero_of_injective_algebraMap (algebraMap L (B i)).injective

/-- Viewing an Ω-point of the scalar extension of the Weil restriction
as an Ω-point of the original Weil restriction. -/
def forgetBase : Points (ZeroCycle.structureMap L W) Ω ≃ Points W Ω :=
  (basePoints W (toBase k L) (toBase L Ω)).trans <|
    retag (by
      unfold toBase
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq k L Ω).symm)) W

end ConjectureE.Transfer.Weil
