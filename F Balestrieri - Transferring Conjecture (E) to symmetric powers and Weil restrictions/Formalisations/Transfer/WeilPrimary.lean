import Transfer.WeilTracePoint
import Transfer.PushdownCriterion

/-! # Primary approximation on a single Weil restriction

The adelic point of the source is recovered from the tensor components
of the given point on the Weil restriction. Testing with the finite
étale trace proves primary orthogonality at all places, and the norm
in Lemma 4.1 supplies the degree-one approximant.
-/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ProjectiveWeil
open ConjectureEGeometry.ZeroCycles.Localization (Factor FactorField)
namespace ConjectureE.Transfer.Weil
open Adelic Brauer Lifting Adelic.Arithmetic GeometricModels CompletionFactors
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
local notation "ε" => ConjectureEGeometry.ProjectiveWeil.evaluation b p (i := j)

/-- An adelic point of the Weil restriction yields an adelic point of
the original variety, with the exact evaluation identity for every
Brauer class. -/
theorem adelic_sections (t : Adelic.Points W) :
    ∃ x : Adelic.Points p,
      (∀ v i, x (places k K ⟨v,i⟩) =
        Pushdown.along p (fieldEquiv K v i) (localEquiv b p j (t v) i)) ∧
      ∀ a : Br X, completedBrauerManin p (residues (targets p x)) a =
        completedBrauerManin W (residues (targets W t)) (ConjectureE.Weil.trace W ε a) := by
  obtain ⟨x,hx,he⟩ := adelic_of_extension_points k p
    (fun v => localEquiv b p j (t v))
  refine ⟨x,hx,fun a => ?_⟩
  rw [he,completedBrauerManin_targets]
  apply finsum_congr
  intro v
  rw [traceAtPoint]
  rfl

/-- The order of the trace divides the original order, so the set of
testing primes is unchanged. -/
theorem primary_sections {P : Finset ℕ} (t : Adelic.Points W)
    (ht : PrimaryOrthogonal W P t) :
    ∃ x : Adelic.Points p, PrimaryOrthogonal p P x ∧
      ∀ v i, x (places k K ⟨v,i⟩) =
        Pushdown.along p (fieldEquiv K v i) (localEquiv b p j (t v) i) := by
  obtain ⟨x,hx,he⟩ := adelic_sections b p j t
  refine ⟨x,?_,hx⟩
  rintro a ⟨r,hr⟩
  exact (he a).trans (ht _ ⟨r,by rw [← map_nsmul,hr,map_zero]⟩)

/-- The single-field degree-one approximation argument in §6. -/
theorem pointApproximationAt (hp : ProjectiveOver p)
    {n : ℕ+} {P : Finset ℕ} (app : PointApproximationAt p n P) :
    PointApproximationAt W n P := by
  intro S hS t ht
  obtain ⟨x,hx,he⟩ := primary_sections b p j t ht
  obtain ⟨z,hz,hm⟩ := app _ (finite_preimage K S hS) x hx
  refine ⟨norm b p j z,?_,?_⟩
  · rw [lemma_4_1_ii,hz,one_pow]
  intro v hv
  have ht' : localPoint b p j (localEquiv b p j (t v)) = t v :=
    (localEquiv b p j).symm_apply_apply _
  refine (norm_localPoint b p j hp z (localEquiv b p j (t v)) n.val ?_).trans ?_
  · intro i
    apply Pushdown.scalarExtension_congr_equiv _ (fieldEquiv K v i)
    rw [← he]
    apply hm
    change below k _ ∈ S
    rw [places_below]
    exact hv
  rw [ht']

end
end ConjectureE.Transfer.Weil
