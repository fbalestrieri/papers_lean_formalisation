import Transfer.SymmetricFixed

/-! # Proposition 3.4 on a prescribed common open
The field is chosen globally. The local matching specifies the residue
fields, the bijection with the places upstairs, the resulting points,
and the equality of zero cycles before passing to rational equivalence. -/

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

variable {U : Scheme.{0}} (j : U ⟶ (globalConfiguration p (i := i) (Fin m)).toScheme) [IsOpenImmersion j]
  [Nonempty U] (a : U ⟶ Y) [IsOpenImmersion a]
  (ha : a ≫ q = j ≫ configurationStructure p (i := i) (Fin m))
local notation "q₁" => structureMap L q
open ConjectureEGeometry.ZeroCycles.Localization
open CompletionFactors Pushdown
attribute [local instance] Weil.rightFactor Pushdown.rightScalars
variable [∀ v : Place L, Algebra k v.FieldAt]
  [∀ v : Place L, IsScalarTower k L v.FieldAt]

section Local
variable (v : Place L) (K : Type) [Field K] [NumberField K] [Algebra L K]
local notation "F" => v.FieldAt
local notation "e" => iteratedExtensionIso L F p

/-- Conditions (i) and (ii) at a given completion. -/
def LocalRealisation (l : Fin m) (n : ℕ+) (t : RationalPoint (Adelic.over (q₁) v))
    (x : FactorPoints (p₁) K v) : Prop :=
  ∃ (y : RationalPoint (Adelic.over (q₁) v)) (u : space F ⟶ U)
    (Z : Finset (ClosedPoint (extended F p))),
    y.val ≫ ZeroCycle.projection F (q₁) ≫ ZeroCycle.projection L q = u ≫ a ∧
    ModN.mkQ n.val (RationalPoint.cls _ y) = ModN.mkQ n.val (RationalPoint.cls _ t) ∧
    Nonempty (MarkedCycleFibre p (i := i) F m l (u ≫ j) Z) ∧
    degree (structureMap F p) (reduced Z) = m ∧
    (∃ f : residueFields (structureMap F p) Z ≃ₐ[F] (F ⊗[L] K),
      Nonempty (Matches (structureMap F p) Z (Adelic.over (p₁) v)
        (e).symm (FactorField L F K) (f.trans (tensorEquiv L F K)) x)) ∧
    (letI := LocallyOfFiniteType.jacobsonSpace (ConjectureEGeometry.ZeroCycles.extensionStructure F p)
     push (e).hom (factorCycle (p₁) K v x) = ∑ z ∈ Z, point z)

end Local

include ha in
/-- Proposition 3.4. The open U may be any common nonempty open given by j and a. -/
theorem proposition_3_4 [Module.Finite k L] (l : Fin m) (hp : Variety p) (hq : Variety q)
    (ht : ∀ n : ℕ, 0 < n → ∀ x : Pic.H (geometricSpace p), n • x = 0 → x = 0)
    [Finite (ModuloConstants (structureMap L p))] (P : Finset ℕ) (hP : ∀ r ∈ P, Nat.Prime r)
    (n : ℕ+) (S : Set (Place L)) (hS : S.Finite)
    (t : Points (q₁)) (ho : PrimaryOrthogonal (q₁) P t) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra L K)
      (x : ∀ v, FactorPoints (p₁) K v) (u : Points (structureMap K (p₁))),
      Module.finrank L K = m ∧ PrimaryOrthogonal (structureMap K (p₁)) P u ∧
      (∀ v j, u (places L K ⟨v,j⟩) = along (structureMap K (p₁)) (fieldEquiv K v j)
        (untranspose (p₁) K v.FieldAt (FactorField L v.FieldAt K j) (x v j))) ∧
      ∀ v ∈ S, LocalRealisation j a v K l n (t v) (x v) := by
  have hw : Nonempty (W).toScheme := ⟨j (Classical.arbitrary U)⟩
  obtain ⟨M⟩ := BrauerGeometry.Incidence.nonempty p i l hp hw BrauerGeometry.Resolution.strong
  have hp' : Variety (p₁) := ProjectiveSpace.variety_extension p hp (toBase k L)
  obtain ⟨A, hA, hpri, cover⟩ := primary_representatives (p₁) P
  obtain ⟨y, d, w, C, T, hsub, good, H, hc', hy, hcongr⟩ :=
    move_on_open M j a ha hp hq ht n S hS t ho hA hpri
  obtain ⟨E, hE⟩ := lemma_2_4_surjective_of_finite (p₁) hp' P hP
  haveI : NumberField E := NumberField.of_module_finite L E
  obtain ⟨K, hK, hNF, hL, x, hd, hdis, hc, hxs⟩ := realize_factors M C E good H
  obtain ⟨u, hu, he⟩ := adelic_of_factor_points (p₁) K x
  refine ⟨K, hK, hNF, hL, x, u, hd, ?_, hu, ?_⟩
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
  intro v hv
  have comp := hc v (hsub hv)
  refine ⟨y v, d v, (C v).Z, hy v, hcongr v, ?_, (C v).deg, ?_, Compatible.push_eq (C v) K comp⟩
  · rw [← hc']
    exact ⟨(C v).marked⟩
  · obtain ⟨f, hf, _⟩ := comp
    exact ⟨f, hf⟩

end Symmetric
end
end ConjectureE.Transfer
