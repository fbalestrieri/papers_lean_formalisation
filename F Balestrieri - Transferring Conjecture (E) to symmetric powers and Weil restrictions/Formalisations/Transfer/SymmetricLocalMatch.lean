import Transfer.SymmetricOnOpen
import Transfer.SymmetricTraceEvaluation

/-! # The configuration cycle in Proposition 3.4
Rephrase the local conclusion intrinsically using the actual support of
Λ. This also shows that no choice of marked fibre affects the conclusion. -/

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
  (v : Place L) (K : Type) [Field K] [NumberField K] [Algebra L K]
local notation "F" => v.FieldAt
local notation "e" => iteratedExtensionIso L F p

include ha in
omit [IsOpenImmersion j] [Nonempty U] [IsOpenImmersion a] in
/-- Conditions (i) and (ii) in the notation of the bijection Λ. -/
theorem localRealisation_iff (l : Fin m) (n : ℕ+) (t : RationalPoint (Adelic.over (q₁) v))
    (x : FactorPoints (p₁) K v) :
    LocalRealisation j a v K l n t x ↔
      ∃ (y : RationalPoint (Adelic.over (q₁) v)) (u : space F ⟶ U)
        (hu : (u ≫ j) ≫ configurationStructure p (i := i) (Fin m) = toBase k F),
        y.val ≫ ZeroCycle.projection F (q₁) ≫ ZeroCycle.projection L q = u ≫ a ∧
        ModN.mkQ n.val (RationalPoint.cls _ y) = ModN.mkQ n.val (RationalPoint.cls _ t) ∧
        (let z := (Configuration.Λ (p := p) (i := i) l ⟨u ≫ j, hu⟩).val
         (∃ f : residueFields (structureMap F p) z.support ≃ₐ[F] (F ⊗[L] K),
           Nonempty (Matches (structureMap F p) z.support (Adelic.over (p₁) v)
             (e).symm (FactorField L F K) (f.trans (tensorEquiv L F K)) x)) ∧
         (letI := LocallyOfFiniteType.jacobsonSpace
              (ConjectureEGeometry.ZeroCycles.extensionStructure F p)
          push (e).hom (factorCycle (p₁) K v x) = z)) := by
  constructor
  · rintro ⟨y, u, Z, hy, hcongr, hZ, _, h, he⟩
    have hu : (u ≫ j) ≫ configurationStructure p (i := i) (Fin m) = toBase k F := by
      rw [Category.assoc, ← ha, ← Category.assoc, ← hy]
      exact point_iteratedExtension v y
    refine ⟨y, u, hu, hy, hcongr, ?_⟩
    let r : Configuration.Points p i m F := ⟨u ≫ j, hu⟩
    have eZ := (Configuration.Λ_iff l r Z).mpr hZ
    dsimp only
    rw [eZ, reduced_support]
    exact ⟨h, he⟩
  rintro ⟨y, u, hu, hy, hcongr, h⟩
  let r : Configuration.Points p i m F := ⟨u ≫ j, hu⟩
  obtain ⟨Z,hZ,FZ⟩ := Configuration.Λ_has_fibre l r
  have hd := (Configuration.Λ l r).property.1
  dsimp only at h
  rw [← hZ, reduced_support] at h
  rw [← hZ] at hd
  exact ⟨y,u,Z,hy,hcongr,FZ,hd,h⟩

end Symmetric
end
end ConjectureE.Transfer
