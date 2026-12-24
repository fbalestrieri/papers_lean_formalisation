import Transfer.WeilGeneration
import Transfer.BrauerDescent

/-! # The isomorphism of equation (6.1)

For each field factor of the tensor algebra, pull back by evaluation,
take the trace, and pull back to the product. The resulting sum induces
an additive equivalence on Brauer groups modulo constants.
-/

open AlgebraicGeometry CategoryTheory
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.ProjectiveWeil
open ConjectureEGeometry.ZeroCycles.Localization (Factor FactorField)
namespace ConjectureE.Transfer.Weil
open SheafLift Brauer
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1250000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra rightFactor factorCharZero

variable {k K L : Type} [Field k] [NumberField k] [Field K] [NumberField K]
  [Algebra k K] [Module.Finite k K] [Field L] [NumberField L] [Algebra k L]
  {ι σ : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k K)
  {X : Scheme.{0}} (p : X ⟶ space K)
  (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion j]

local notation "W" => structureMap b p (i := j)

namespace TensorFactors

variable {I : Type} [Fintype I] {F : I → Type} [∀ i, Field (F i)]
  [∀ i, NumberField (F i)] [∀ i, Algebra L (F i)] [∀ i, Algebra K (F i)]
  [∀ i, Module.Finite L (F i)] (A : TensorFactors k K L F)
  {υ τ : I → Type} [∀ i, Fintype (υ i)] [∀ i, DecidableEq (υ i)]
  (c : ∀ i, Module.Basis (υ i) L (F i))
  (u : ∀ i, ZeroCycle.extended (F i) p ⟶ Proj (MvPolynomial.homogeneousSubmodule (τ i) (F i)))
  [∀ i, IsClosedImmersion (u i)]

local notation "P" => fun i : I => ZeroCycle.structureMap (F i) p
omit [Module.Finite k K] in
/-- Equation (6.1), with the sum of the maps ϕᵢ as its forward map. -/
theorem equation_6_1 (hp : Variety p) (fin : FiniteOverExtensions p) :
    Function.Bijective (A.traceSum b p j c u) := by
  haveI := hp.proper p
  haveI := hp.smooth
  haveI := hp.geometricallyIntegral
  apply A.traceSum_bijective b p j c u hp
  intro i n hn
  exact first_zero_over p IsAlgClosed.lift (finite_brauer_first p fin hn)

/-- The additive isomorphism of equation (6.1). -/
def brauerEquiv (hp : Variety p) (fin : FiniteOverExtensions p) :
    (∀ i, ModuloConstants ((P) i)) ≃+ ModuloConstants (ZeroCycle.structureMap L W) :=
  AddEquiv.ofBijective _ (A.equation_6_1 b p j c u hp fin)

end TensorFactors

/-- The Brauer quotient is finite after every finite extension of k,
including those for which the tensor product has several factors. -/
theorem finite_after (hp : Variety p) (fin : FiniteOverExtensions p) :
    FiniteOverExtensions W := by
  intro L _ _ _
  letI : NumberField L := NumberField.of_module_finite k L
  let I := Factor k L K
  let F := FactorField k L K
  letI (i : I) : NumberField (F i) := NumberField.of_module_finite L (F i)
  let c (i : I) := Module.finBasis L (F i)
  obtain ⟨d,v,hv,he⟩ := hp.projective
  choose u hu using fun i : I => ProjectiveSpace.embedding_extension
    (ZeroCycle.toBase K (F i)) p v he
  letI (i : I) : IsClosedImmersion (u i) := (hu i).1
  haveI (i : I) : Finite (ModuloConstants (ZeroCycle.structureMap (F i) p)) := fin (F i)
  let e := (TensorFactors.canonical k K L).brauerEquiv
    (υ := fun i => Fin (Module.finrank L (F i))) (τ := fun _ => Fin (d+1)) b p j c u hp fin
  exact Finite.of_surjective _ e.surjective

end
end ConjectureE.Transfer.Weil
