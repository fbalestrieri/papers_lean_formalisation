import Transfer.SymmetricChoice
import Transfer.SymmetricResidue
import Transfer.PushdownRealisation

/-! The precise factor matching of Proposition 3.4(ii), using each
closed point of the reduced support exactly once. -/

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

section Local
variable (v : Place L) [Algebra k v.FieldAt] [IsScalarTower k L v.FieldAt]

local notation "F" => v.FieldAt
local notation "e" => iteratedExtensionIso L F p

variable {M v} {N : ℕ+} {y : RationalPoint (Adelic.over (structureMap L M.s) v)}
  (C : LocalData M v y N) (K : Type) [Field K] [NumberField K] [Algebra L K]

def Compatible (x : FactorPoints (p₁) K v) : Prop :=
  ∃ f : residueFields (structureMap F p) C.Z ≃ₐ[F] (F ⊗[L] K),
    Nonempty (Matches (structureMap F p) C.Z (Adelic.over (p₁) v)
      (e).symm (FactorField L F K) (f.trans (tensorEquiv L F K)) x) ∧
    factorCycle (p₁) K v x = C.cycle

omit [NumberField k] in
theorem compatible_of_tensor
    (f : F ⊗[L] K ≃ₐ[F] residueFields (structureMap F p) C.Z) :
    ∃ x, Compatible C K x := by
  obtain ⟨x, hx, hc⟩ := match_cycle (structureMap F p) C.Z (Adelic.over (p₁) v)
    (e).symm (FactorField L F K) (inv_base v) (f.symm.trans (tensorEquiv L F K))
  exact ⟨x, f.symm, hx, hc⟩

omit [NumberField k] in
theorem Compatible.push_eq {x : FactorPoints (p₁) K v} (h : Compatible C K x) :
    letI := LocallyOfFiniteType.jacobsonSpace (ConjectureEGeometry.ZeroCycles.extensionStructure F p)
    push (e).hom (factorCycle (p₁) K v x) = ∑ z ∈ C.Z, point z := by
  obtain ⟨_, _, he⟩ := h
  rw [he]
  exact C.push_cycle

end Local

section Global
variable [∀ v : Place L, Algebra k v.FieldAt]
  [∀ v : Place L, IsScalarTower k L v.FieldAt] {N : ℕ+} {t : Points (structureMap L M.s)}
  (C : ∀ v, LocalData M v (t v) N)

omit [NumberField k] [∀ v : Place L, IsScalarTower k L v.FieldAt] in
theorem prescribe (E : Type) [Field E] [NumberField E] [Algebra L E]
    (T : Set (Place L)) (hT : T.Finite) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra L K),
      Module.finrank L K = m ∧ IsField (E ⊗[L] K) ∧
        ∀ v ∈ T, Nonempty (v.FieldAt ⊗[L] K ≃ₐ[v.FieldAt]
          residueFields (structureMap v.FieldAt p) (C v).Z) := by
  let I (v : T) := ↥(C v.val).Z
  let B (v : T) (j : I v) := Disc.Residue (structureMap v.val.FieldAt p) j.val
  have he (v : T) : Module.finrank v.val.FieldAt (∀ j, B v j) = m :=
    Int.ofNat_injective ((dimension_fields (structureMap v.val.FieldAt p)
      (C v.val).Z).trans (C v.val).deg)
  obtain ⟨K, hK, hN, hA, hd, hs, h⟩ := prescribed_local_products E T hT
    (Nat.zero_lt_of_lt l.isLt) I B he
  exact ⟨K, hK, hN, hA, hd, hs, fun v hv => h ⟨v,hv⟩⟩

omit [NumberField k] in
theorem realize_factors (E : Type) [Field E] [NumberField E] [Algebra L E]
    {T : Finset (Place L)} {A : Set (Br (extended L p))}
    (good : GoodOutside (p₁) T A)
    (hs : ∀ b ∈ A, localSum (p₁) T (fun v => (C v).cycle) b = 0) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra L K)
        (x : ∀ v, FactorPoints (p₁) K v),
      Module.finrank L K = m ∧ IsField (E ⊗[L] K) ∧ (∀ v ∈ T, Compatible (C v) K (x v)) ∧
        ∀ b ∈ A, ∑ᶠ v, factorPairing (p₁) K v (x v) b = 0 := by
  classical
  obtain ⟨K, hK, hN, hA, hd, hdis, h⟩ := prescribe M C E T T.finite_toSet
  have H (v : Place L) : ∃ x : FactorPoints (p₁) K v, v ∈ T → Compatible (C v) K x := by
    by_cases hv : v ∈ T
    · obtain ⟨x, hx⟩ := compatible_of_tensor (C v) K (h v hv).some
      exact ⟨x, fun _ => hx⟩
    obtain ⟨y⟩ := (good v hv).2.1
    exact ⟨fun _ => RationalPoint.extend _ _ y, fun h' => (hv h').elim⟩
  choose x hx using H
  refine ⟨K, hK, hN, hA, x, hd, hdis, hx, fun b hb => ?_⟩
  rw [finsum_eq_sum_of_support_subset _ (s := T)]
  · refine Eq.trans ?_ (hs b hb)
    apply Finset.sum_congr rfl
    intro v hv
    obtain ⟨_, _, he⟩ := hx v hv
    rw [factorPairing_eq, he]
  intro v hv
  by_contra h'
  exact hv (factorPairing_zero (p₁) K good h' (x v) hb)

end Global
end Symmetric
end
end ConjectureE.Transfer
