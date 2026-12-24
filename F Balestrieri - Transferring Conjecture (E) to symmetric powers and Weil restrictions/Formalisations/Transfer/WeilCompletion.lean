import Transfer.CompletionFactorsTensor
import Transfer.WeilTupleEquiv

/-! # Lemma 4.1 and the local formulae of §6 at named completions

The factors are indexed by the places of K over v. Each field is the
completion at that place, with its continuous map from the completion at v.
-/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ProjectiveWeil
namespace ConjectureE.Transfer.Weil
open Adelic Brauer Lifting Adelic.Arithmetic GeometricModels CompletionFactors
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1250000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra fibreFinite completionAlgebra completionFinite

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
  [Algebra k K] [Module.Finite k K]
  {ι σ : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k K)
  {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
  (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ K)) [IsClosedImmersion j]
  (v : Place k)

local notation "W" => structureMap b p (i := j)
local notation "ε" => ConjectureEGeometry.ProjectiveWeil.evaluation b p (i := j)
local notation "A" => CompletionFactors.tensor K v
local notation "J" => Above K v

/-- At every place of k, including the archimedean places. -/
def completionPoints : RationalPoint (Adelic.over W v) ≃
    (∀ w : J, RationalPoint (Adelic.over p w.val)) :=
  (A).tupleEquiv b p j

/-- Local evaluation of the trace in the Brauer group of the completion at v. -/
theorem trace_completion (t : RationalPoint (Adelic.over W v)) (a : Br X) :
    brauerPullback (t.val ≫ ZeroCycle.projection v.FieldAt W) (ConjectureE.Weil.trace W ε a) =
      ∑ w : J, corestrict (K := v.FieldAt) (brauerPullback
        ((completionPoints b p j v t w).val ≫ ZeroCycle.projection w.val.FieldAt p) a) :=
  (A).trace_tuple b p j t a

theorem invariant_completion_sum (t : RationalPoint (Adelic.over W v)) (a : Br X) :
    canonical k v (brauerPullback (t.val ≫ ZeroCycle.projection v.FieldAt W)
      (ConjectureE.Weil.trace W ε a)) =
      ∑ w : J, canonical K w.val (brauerPullback
        ((completionPoints b p j v t w).val ≫ ZeroCycle.projection w.val.FieldAt p) a) := by
  rw [trace_completion,map_sum]
  exact Finset.sum_congr rfl fun w _ => invariant_completion K v w _

variable [IsProper p] {υ τ : CompletionFactors.Above K v → Type} [∀ w, Fintype (υ w)] [∀ w, DecidableEq (υ w)]
    (c : ∀ w : CompletionFactors.Above K v, Module.Basis (υ w) v.FieldAt w.val.FieldAt)
    (u : ∀ w : CompletionFactors.Above K v, localScheme p w.val ⟶ Proj (MvPolynomial.homogeneousSubmodule (τ w) w.val.FieldAt))
    [∀ w, IsClosedImmersion (u w)]

/-- Scalar extension in Lemma 4.1(iv), with the actual places above v. -/
theorem norm_completion (x : CH0 p) :
    CH0.scalarExtension v.FieldAt W (norm b p j x) =
      ((A).schemeProduct (υ := υ) (τ := τ) b p j c u).product (fun w : J =>
        norm (c w) (Adelic.over p w.val) (u w) (CH0.scalarExtension w.val.FieldAt p x)) :=
  lemma_4_1_iv (υ := υ) (τ := τ) b p j (A) c u x

omit [Module.Finite k K] in
/-- The exterior product at the tuple of local points is exactly its
class on the local Weil restriction. -/
theorem norm_completion_point (t : RationalPoint (Adelic.over W v)) :
    ((A).schemeProduct (υ := υ) (τ := τ) b p j c u).product (fun w : J =>
      norm (c w) (Adelic.over p w.val) (u w)
        (RationalPoint.cls _ (completionPoints b p j v t w))) =
      RationalPoint.cls _ t := by
  let x := completionPoints b p j v t
  have he : (A).tuplePoint (υ := υ) (τ := τ) b p j c u x = t :=
    ((A).tupleEquiv b p j).injective ((A).tupleEquiv_tuplePoint (υ := υ) (τ := τ) b p j c u x)
  simp only [norm_rational]
  exact (((A).schemeProduct (υ := υ) (τ := τ) b p j c u).product_sections
    ((A).tuplePoint (υ := υ) (τ := τ) b p j c u x)
    _ ((A).projection_tuple (υ := υ) (τ := τ) b p j c u x)).trans (congrArg (RationalPoint.cls _) he)

end
end ConjectureE.Transfer.Weil
