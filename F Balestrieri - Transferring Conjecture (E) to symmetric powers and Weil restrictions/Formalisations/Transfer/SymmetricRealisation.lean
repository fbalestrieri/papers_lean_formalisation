import Transfer.SymmetricFactors
import Transfer.BrauerStability
import Transfer.SymmetricFiniteTests

/-! Proposition 3.4 on a marked resolution, including compatibility with
the specified completions and the isomorphism of local residue fields. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ProjectiveQuotient
open ConjectureEGeometry.WeilEvaluation
open scoped TensorProduct
namespace ConjectureE.Transfer
open ZeroCycle Adelic Brauer Lifting Adelic.Arithmetic GeometricModels SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1250000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra MarkedCycleFibre.algebra
  MarkedCycleFibre.finite MarkedCycleFibre.closed ZeroCycle.finite_over_base

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  {X Y : Scheme.{0}} {p : X ⟶ space k} {q : Y ⟶ space k} [IsProper p] [IsProper q]
open ConjectureEGeometry.AuxiliaryIncidence ConjectureEGeometry.CorrespondenceCycles
open ConjectureEGeometry.FlatCurvePullback
namespace Symmetric

variable {σ : Type} {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)}
  [IsClosedImmersion i] {m : ℕ} {l : Fin m} (M : MarkedResolution p i l)

local notation "W" => globalConfiguration p (i := i) (Fin m)
local notation "p₁" => structureMap L p
local notation "s₁" => structureMap L M.s
open ConjectureEGeometry.ZeroCycles.Localization
open CompletionFactors Pushdown
attribute [local instance] Weil.rightFactor Pushdown.rightScalars
variable [∀ v : Place L, Algebra k v.FieldAt]
  [∀ v : Place L, IsScalarTower k L v.FieldAt]

def Realised (P : Finset ℕ) (n : ℕ+) (S : Set (Place L)) (t : Points (s₁)) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra L K)
    (x : ∀ v, FactorPoints (p₁) K v) (u : Points (structureMap K (p₁))),
    Module.finrank L K = m ∧ PrimaryOrthogonal (structureMap K (p₁)) P u ∧
    (∀ v j, u (places L K ⟨v,j⟩) = along (structureMap K (p₁)) (fieldEquiv K v j)
      (untranspose (p₁) K v.FieldAt (FactorField L v.FieldAt K j) (x v j))) ∧
    ∀ v ∈ S, ∃ C : LocalData M v (t v) n, Compatible C K (x v)

variable [Nonempty (globalConfiguration p (i := i) (Fin m)).toScheme]

omit [NumberField k] in
theorem marked_realisation (hp : Variety p)
    [Finite (ModuloConstants (structureMap L p))] (P : Finset ℕ)
    (surj : DisjointPrimary (p₁) P) (n : ℕ+) (S : Set (Place L)) (hS : S.Finite)
    (t : Points (s₁)) (ht : PrimaryOrthogonal (s₁) P t) :
    Realised M P n S t := by
  have hp' : Variety (p₁) := ProjectiveSpace.variety_extension p hp (toBase k L)
  obtain ⟨A, hA, hP, cover⟩ := primary_representatives (p₁) P
  obtain ⟨T, N, hsub, good, hn, hsum⟩ :=
    trace_tests (M.diagram.extend L) hp' ht hA hP n S hS
  let C := fun v => (move_local M v t N).some
  have H := hsum (fun v => (C v).cycle) (fun v _ => moved_test M v t (C v))
  obtain ⟨E, hE⟩ := surj
  haveI : NumberField E := NumberField.of_module_finite L E
  obtain ⟨K, hK, hNF, hL, x, hd, hdis, hc, hxs⟩ := realize_factors M C E good H
  obtain ⟨u, hu, he⟩ := adelic_of_factor_points (p₁) K x
  refine ⟨K, hK, hNF, hL, x, u, hd, ?_, hu, fun v hv => ⟨(C v).smaller hn, ?_⟩⟩
  · intro b hb
    have hb' : Primary P (modConstants (structureMap K (p₁)) b) := by
      obtain ⟨r, hr⟩ := hb
      exact ⟨r, by rw [← map_nsmul, hr, map_zero]⟩
    obtain ⟨a, ha, ha'⟩ := hE K hdis _ hb'
    obtain ⟨c, hca, hc'⟩ := cover a ha
    have hv : Variety (structureMap K (p₁)) :=
      ProjectiveSpace.variety_extension _ hp' (toBase L K)
    rw [← hc', restrictModulo_mk] at ha'
    exact (point_pairing_modulo _ hv u ha'.symm).trans ((he c).trans (hxs c hca))
  · exact hc v (hsub hv)

omit [NumberField k] in
theorem proposition_3_4_marked (hp : Variety p)
    [Finite (ModuloConstants (structureMap L p))] (P : Finset ℕ) (hP : ∀ r ∈ P, Nat.Prime r)
    (n : ℕ+) (S : Set (Place L)) (hS : S.Finite)
    (t : Points (s₁)) (ht : PrimaryOrthogonal (s₁) P t) :
    Realised M P n S t :=
  marked_realisation M hp P
    (lemma_2_4_surjective_of_finite (p₁) (ProjectiveSpace.variety_extension p hp (toBase k L)) P hP)
    n S hS t ht

end Symmetric
end
end ConjectureE.Transfer
