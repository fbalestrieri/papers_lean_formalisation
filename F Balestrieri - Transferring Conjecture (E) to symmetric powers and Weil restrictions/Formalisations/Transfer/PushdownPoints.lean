import Transfer.PushdownTransport
import Transfer.CompletionFactors
import Transfer.FactorPairing

/-! # From points over tensor factors to adelic points

The finite support of étale evaluation justifies regrouping the invariant
sum by the place below. Both statements concern actual points over the
completions selected for L, including all its archimedean places.
-/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ZeroCycles.Localization
namespace ConjectureE.Transfer
open ZeroCycle Adelic Adelic.Arithmetic Lifting Brauer GeometricModels
open CompletionFactors Pushdown
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1050000

attribute [local instance] Weil.rightFactor Pushdown.rightScalars

private theorem finite_sigma_sum {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
    (f : (Σ i, J i) → QModZ) (h : Function.HasFiniteSupport f) :
    ∑ᶠ i, f i = ∑ᶠ i, ∑ j : J i, f ⟨i,j⟩ := by
  classical
  have hf : (Function.support f).Finite := h
  let S := (hf.image Sigma.fst).toFinset
  have hs (i : Σ i, J i) (hi : f i ≠ 0) : i.fst ∈ S :=
    (hf.image Sigma.fst).mem_toFinset.mpr ⟨i,hi,rfl⟩
  rw [finsum_eq_sum_of_support_subset f (s := S.sigma (fun _ => Finset.univ)) (by
        intro i hi; exact Finset.mem_sigma.mpr ⟨hs i hi,Finset.mem_univ _⟩),
    Finset.sum_sigma]
  symm
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra hn
  exact hi (Finset.sum_eq_zero fun j _ => Classical.byContradiction fun h' => hn (hs ⟨i,j⟩ h'))

section Extension

variable (F : Type) [Field F] [NumberField F]
    {L : Type} [Field L] [NumberField L] [Algebra F L] {Y : Scheme.{0}}
    (q : Y ⟶ Spec (.of L)) [IsProper q]

/-- Points on the L-scheme over the individual field factors of F_v ⊗ L. -/
abbrev ExtensionPoints (v : Place F) :=
  ∀ j : Factor F v.FieldAt L, RationalPoint (structureMap (FactorField F v.FieldAt L j) q)

def extensionPairing (v : Place F) (x : ExtensionPoints F q v) (b : Br Y) : QModZ :=
  canonical F v (∑ j : Factor F v.FieldAt L, corestrict (K := v.FieldAt)
    (brauerPullback ((x j).val ≫ projection (FactorField F v.FieldAt L j) q) b))

omit [Algebra F L] in
theorem finite_point_invariants (t : Points q) (b : Br Y) :
    Function.HasFiniteSupport (fun w : Place L =>
      canonical L w (brauerPullback ((t w).val ≫ projection w.FieldAt q) b)) := by
  apply (Adelic.finite_invariant q local_line (canonical L) (finite_evaluation q) b).subset
  intro w hw
  refine ⟨targets q t w,?_⟩
  change canonical L w (localEval q w (local_line w) (targets q t w) b) ≠ 0
  rw [localEval_target]
  exact hw

/-- This version allows arbitrary Brauer classes on the L-scheme. -/
theorem adelic_of_extension_points (x : ∀ v, ExtensionPoints F q v) :
    ∃ t : Points q,
      (∀ v j, t (places F L ⟨v,j⟩) = along q (fieldEquiv L v j) (x v j)) ∧
      ∀ b : Br Y, completedBrauerManin q (residues (targets q t)) b =
        ∑ᶠ v, extensionPairing F q v (x v) b := by
  let P (w : Place L) := RationalPoint (Adelic.over q w)
  let a (j : CompletionFactors.Index F L) : P (places F L j) :=
    along q (fieldEquiv L j.1 j.2) (x j.1 j.2)
  let t : Points q := Equiv.piCongrLeft P (places F L) a
  have ht (v : Place F) (j : Factor F v.FieldAt L) :
      t (places F L ⟨v,j⟩) = along q (fieldEquiv L v j) (x v j) :=
    Equiv.piCongrLeft_apply_apply P (places F L) a ⟨v,j⟩
  refine ⟨t,ht,fun b => ?_⟩
  have hf := (finite_point_invariants q t b).comp_of_injective (places F L).injective
  rw [completedBrauerManin_targets,← finsum_comp_equiv (places F L)]
  refine (finite_sigma_sum _ hf).trans ?_
  apply finsum_congr
  intro v
  rw [extensionPairing,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Function.comp_apply,ht,along_projection,brauerPullback_comp,AddMonoidHom.comp_apply]
  exact (CompletionFactors.invariant L v j _).symm

end Extension

variable {F : Type} [Field F] [NumberField F] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of F)) [IsProper p] (L : Type) [Field L] [NumberField L] [Algebra F L]

def turn (v : Place F) (x : FactorPoints p L v) : ExtensionPoints F (structureMap L p) v :=
  fun j => untranspose p L v.FieldAt (FactorField F v.FieldAt L j) (x j)

omit [IsProper p] in
theorem extensionPairing_restriction (v : Place F) (x : FactorPoints p L v) (b : Br X) :
    extensionPairing F (structureMap L p) v (turn p L v x) (brauerPullback (projection L p) b) =
      factorPairing p L v x b := by
  unfold extensionPairing factorPairing
  apply congrArg
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg
  unfold turn
  rw [← AddMonoidHom.comp_apply,← brauerPullback_comp,Category.assoc,untranspose_projection,
    brauerPullback_comp _ (projection _ _ ≫ projection _ _),brauerPullback_comp]
  rw [brauerPullback_comp]
  rfl

/-- Proposition 3.2(ii), the comparison for a tuple prescribed over the
local tensor factors. It includes the equality of invariant sums for
every Brauer class from the base. -/
theorem adelic_of_factor_points (x : ∀ v, FactorPoints p L v) :
    ∃ t : Points (structureMap L p),
      (∀ v j, t (places F L ⟨v,j⟩) = along (structureMap L p) (fieldEquiv L v j)
        (untranspose p L v.FieldAt (FactorField F v.FieldAt L j) (x v j))) ∧
      ∀ b : Br X, completedBrauerManin (structureMap L p)
        (residues (targets (structureMap L p) t)) (brauerPullback (projection L p) b) =
          ∑ᶠ v, factorPairing p L v (x v) b := by
  obtain ⟨t,ht,he⟩ := adelic_of_extension_points F (structureMap L p) (fun v => turn p L v (x v))
  exact ⟨t,ht,fun b => (he _).trans (finsum_congr fun v => extensionPairing_restriction p L v (x v) b)⟩

end
end ConjectureE.Transfer
