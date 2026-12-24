import Transfer.SymmetricMapDisplay
import Transfer.SymmetricFactors

/-! # The tuple in Proposition 4.2 represents the specified smooth point -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry
open ConjectureEGeometry.ProjectiveQuotient ConjectureEGeometry.WeilEvaluation
open ConjectureEGeometry.ZeroCycles.Localization (Factor FactorField)
namespace ConjectureE.Transfer.Reconstruction
open ZeroCycle Adelic GeometricModels SheafLift Symmetric Pushdown CompletionFactors
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1250000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra Weil.rightFactor Pushdown.rightScalars
  Weil.factorCharZero ZeroCycle.finite_over_base

variable {k L K : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
    [Field K] [NumberField K] [Algebra L K] {X : Scheme.{0}} {p : X ⟶ space k} [IsProper p]
    {σ τ : Type} {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)}
    [IsClosedImmersion i] {m : ℕ} {l : Fin m} {M : MarkedResolution p i l}

local notation "p₁" => structureMap L p
local notation "p₂" => structureMap K (p₁)
local notation "s₁" => structureMap L M.s
local notation "b" => Module.finBasis L K

omit [NumberField k] [NumberField L] [NumberField K] [IsProper p] in
theorem projection_comp_structure :
    (ZeroCycle.projection K (p₁) ≫ ZeroCycle.projection L p) ≫ p =
      (p₂) ≫ toBase L K ≫ toBase k L := by
  rw [Category.assoc,ZeroCycle.projection,ZeroCycle.projection,pullback.condition,
    ← Category.assoc,show pullback.fst (p₁) _ ≫ (p₁) = (p₂) ≫ toBase L K from
      pullback.condition,Category.assoc]

variable (j : extended K (structureMap L p) ⟶ Proj (MvPolynomial.homogeneousSubmodule τ K))
    [IsClosedImmersion j]
local notation "W" => ProjectiveWeil.structureMap b (p₂) (i := j)

def diagram : SymmetricMap.Family p W K :=
  SymmetricMap.weil p (p₂) _ projection_comp_structure b j

variable {v : Place L} [Algebra k v.FieldAt] [IsScalarTower k L v.FieldAt]
    {N : ℕ+} {y : RationalPoint (Adelic.over (structureMap L M.s) v)} (C : LocalData M v y N)
    (x : FactorPoints (structureMap L p) K v)

local notation "F" => v.FieldAt
local notation "J" => Factor L F K
local notation "B" => FactorField L F K
local notation "q" => Adelic.over (p₁) v
local notation "e" => iteratedExtensionIso L F p

def tuple (r : J) : RationalPoint (structureMap (B r) (p₂)) :=
  untranspose (p₁) K F (B r) (x r)

def entry (r : J) : space (B r) ⟶ extended F p :=
  ((x r).val ≫ ZeroCycle.projection (B r) (q)) ≫ (e).hom

omit [NumberField k] [NumberField K] [IsProper p] in
theorem entry_over (r : J) : entry x r ≫ structureMap F p = toBase F (B r) := by
  rw [entry,Category.assoc,show (e).hom ≫ structureMap F p = (q) from iteratedExtensionIso_structure L F p,Category.assoc,
    show ZeroCycle.projection (B r) (q) ≫ (q) = structureMap (B r) (q) ≫ toBase F (B r)
      from pullback.condition,← Category.assoc,(x r).property,Category.id_comp]

omit [NumberField k] [NumberField K] [IsProper p] in
theorem entry_projection (r : J) :
    entry x r ≫ ZeroCycle.projection F p = (tuple x r).val ≫
      ZeroCycle.projection (B r) (p₂) ≫ ZeroCycle.projection K (p₁) ≫
        ZeroCycle.projection L p := by
  rw [entry,Category.assoc,show (e).hom ≫ ZeroCycle.projection F p = ZeroCycle.projection F (p₁) ≫ ZeroCycle.projection L p from iteratedExtensionIso_projection L F p,tuple,
    untranspose_projection_assoc,Category.assoc]

omit [NumberField k] in
theorem entry_cycle (r : J) :
    letI := LocallyOfFiniteType.jacobsonSpace (ZeroCycles.extensionStructure F p)
    letI := LocallyOfFiniteType.jacobsonSpace (structureMap F p)
    letI := finite_source_ft _ _ (entry_over x r)
    push (e).hom (ZeroCycle.norm (B r) (q) (sectionCycle _ (x r).val (x r).property)) =
      ofFieldPoint (entry x r) := by
  haveI := LocallyOfFiniteType.jacobsonSpace (ZeroCycles.extensionStructure F p)
  haveI := LocallyOfFiniteType.jacobsonSpace (structureMap F p)
  haveI := LocallyOfFiniteType.jacobsonSpace (q)
  haveI := LocallyOfFiniteType.jacobsonSpace (structureMap (B r) (q))
  haveI := projection_finite (B r) (q)
  haveI := finite_source_ft (structureMap (B r) (q)) (x r).val
    (by rw [toBase_self]; exact (x r).property)
  change push (e).hom (push (ZeroCycle.projection (B r) (q)) (ofFieldPoint _)) = _
  rw [push_ofFieldPoint,push_ofFieldPoint]
  rfl

theorem displays (h : Compatible C K x) :
    (diagram j).Displays i (Weil.localPoint b (p₂) j (tuple x)) C.u := by
  haveI (r : J) := finite_source_ft _ _ (entry_over x r)
  apply SymmetricMap.display_of_cycle p _ _ projection_comp_structure b j (tuple x) C.marked (entry x)
    (entry_over x) (entry_projection x)
  have hh := Compatible.push_eq C K h
  haveI := LocallyOfFiniteType.jacobsonSpace (ZeroCycles.extensionStructure F p)
  haveI := LocallyOfFiniteType.jacobsonSpace (structureMap F p)
  refine Eq.trans ?_ hh
  rw [factorCycle,map_sum]
  exact Finset.sum_congr rfl fun r _ => (entry_cycle x r).symm

end
end ConjectureE.Transfer.Reconstruction
