import Transfer.WeilPrimary
import Transfer.WeilExteriorApproximation
import Transfer.PushdownExact

/-! # The uniform point approximation criterion in §6

After a finite extension L/k the tensor algebra may split into several
factors. Each factor is a number field over K, so one prime set
supplied over K works for the entire product over L.
-/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ProjectiveWeil
open ConjectureEGeometry.ZeroCycles.Localization (Factor FactorField)
namespace ConjectureE.Transfer.Weil
open Adelic Brauer Lifting Adelic.Arithmetic GeometricModels
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1150000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra rightFactor factorCharZero

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
  [Algebra k K] [Module.Finite k K]
  {ι σ : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k K)
  {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) [IsProper p]
  (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion j]

local notation "W" => structureMap b p (i := j)

/-- In particular, L need not be linearly disjoint from K. -/
theorem pointApproximationAfter (hp : Variety p) (app : PrimaryPointApproximation p) :
    PrimaryPointApproximation W := by
  intro n
  obtain ⟨P,hP,hdiv,happ⟩ := app n
  refine ⟨P,hP,hdiv,?_⟩
  intro L _ _ _
  let I := Factor k L K
  let F := FactorField k L K
  letI (i : I) : NumberField (F i) := NumberField.of_module_finite L (F i)
  let c (i : I) := Module.finBasis L (F i)
  obtain ⟨d,v,hv,he⟩ := hp.projective
  choose u hu using fun i : I => ProjectiveSpace.embedding_extension
    (ZeroCycle.toBase K (F i)) p v he
  letI (i : I) : IsClosedImmersion (u i) := (hu i).1
  let D := (TensorFactors.canonical k K L).schemeProduct (υ := fun i => Fin (Module.finrank L (F i)))
    (τ := fun _ => Fin (d+1)) b p j c u
  apply D.pointApproximationAt
  intro i
  have hf : Variety (ZeroCycle.structureMap (F i) p) :=
    ProjectiveSpace.variety_extension p hp (ZeroCycle.toBase K (F i))
  exact pointApproximationAt (c i) _ (u i) hf.projective (happ (F i))

/-- The arithmetic argument of §6 starting with exactness and Brauer
finiteness after every finite extension of K. -/
theorem primary_of_exact (hp : Variety p) (hE : ExactAfter p) (fin : FiniteOverExtensions p) :
    PrimaryPointApproximation W :=
  pointApproximationAfter b p j hp (Birational.approximation_of_exact hp hE fin)

end
end ConjectureE.Transfer.Weil
