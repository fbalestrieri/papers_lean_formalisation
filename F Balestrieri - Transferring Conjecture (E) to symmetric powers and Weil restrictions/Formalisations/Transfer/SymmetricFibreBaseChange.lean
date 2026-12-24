import Transfer.BirationalMove
import ConjectureE.Adelic.TraceModulo
import ConjectureE.SymmetricModels.CorrespondencePoint

/-! Transport of a marked fibre under successive field extensions.
The class in the modified local Chow group comes from an actual cycle
on the twice extended scheme. -/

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
open ConjectureEGeometry.FlatCurvePullback
namespace Symmetric

variable (v : Place L) [Algebra k v.FieldAt] [IsScalarTower k L v.FieldAt]

local notation "F" => v.FieldAt
local notation "p₁" => structureMap L p
local notation "q₁" => structureMap L q
local notation "e" => iteratedExtensionIso L F p

omit [IsProper p] [NumberField k] in
theorem inv_base : (e).inv ≫ structureMap F (p₁) = structureMap F p := by
  rw [Iso.inv_comp_eq]
  exact (iteratedExtensionIso_structure L F p).symm

omit [IsProper p] [NumberField k] in
theorem inv_proj : (e).inv ≫ ZeroCycle.projection F (p₁) ≫ ZeroCycle.projection L p =
    ZeroCycle.projection F p := by
  rw [Iso.inv_comp_eq]
  exact (iteratedExtensionIso_projection L F p).symm

theorem point_over {s : Y ⟶ space L} (x : RationalPoint (Adelic.over s v)) :
    (x.val ≫ ZeroCycle.projection F s) ≫ s = toBase L F := by
  rw [Category.assoc]
  change x.val ≫ pullback.fst _ _ ≫ _ = _
  rw [pullback.condition, ← Category.assoc, x.property, Category.id_comp]

omit [IsProper q] [NumberField k] in
theorem point_iteratedExtension (x : RationalPoint (Adelic.over (q₁) v)) :
    (x.val ≫ ZeroCycle.projection F (q₁) ≫ ZeroCycle.projection L q) ≫ q = toBase k F := by
  rw [← Category.assoc, Category.assoc]
  change _ ≫ pullback.fst _ _ ≫ _ = _
  rw [pullback.condition, ← Category.assoc]
  change ((x.val ≫ ZeroCycle.projection F (q₁)) ≫ (q₁)) ≫ toBase k L = _
  rw [point_over v x]
  exact fieldExtensionMap_comp L F

variable (D : FlatDiagram q p)

omit [NumberField k] in
theorem at_point_iteratedExtension (x : RationalPoint (Adelic.over (q₁) v))
    {S : Scheme.{0}} (r : S ⟶ space F) [IsFinite r] (d : S ⟶ D.source)
    (cart : IsPullback d r D.left
      (x.val ≫ ZeroCycle.projection F (q₁) ≫ ZeroCycle.projection L q))
    (i : S ⟶ extended F p) [IsClosedImmersion i]
    (hi : i ≫ structureMap F p = r) (he : i ≫ ZeroCycle.projection F p = d ≫ D.right) :
    letI := LocallyOfFiniteType.jacobsonSpace (ConjectureEGeometry.ZeroCycles.extensionStructure F (ConjectureEGeometry.ZeroCycles.extensionStructure L p))
    (D.extend L).atPlace v (pointClass v (q₁) x.val x.property) =
      localClass (p₁) v (push (i ≫ (e).inv) (pullCycles r (point (specPoint F)))) := by
  let z := x.val ≫ ZeroCycle.projection F (q₁)
  have hc : IsPullback d r D.left (z ≫ ZeroCycle.projection L q) := by
    simpa only [z, Category.assoc] using cart
  have sq := (extendMap_square L (D.left ≫ q) q D.left rfl).flip
  let u := sq.lift d (r ≫ z) (hc.w.trans (Category.assoc ..).symm)
  have hu : u ≫ ZeroCycle.projection L (D.left ≫ q) = d := sq.lift_fst ..
  have hb : u ≫ (D.extend L).left = r ≫ z := sq.lift_snd ..
  have h : IsPullback u r (D.extend L).left z := hc.of_right' sq
  refine at_point v (D.extend L) x.val x.property r u h _ ?_ ?_
  · change _ ≫ structureMap F (p₁) = _
    rw [Category.assoc, inv_base v, hi]
  apply pullback.hom_ext
  · change _ ≫ ZeroCycle.projection L p = (_ ≫ extendMap L _ _ _ D.over) ≫ ZeroCycle.projection L p
    rw [Category.assoc, Category.assoc i, inv_proj v, he,
      Category.assoc, extendMap_fst, ← Category.assoc u, hu]
  · change _ ≫ (p₁) = _ ≫ (p₁)
    have hπ : ZeroCycle.projection F (p₁) ≫ (p₁) =
        structureMap F (p₁) ≫ toBase L F := pullback.condition
    rw [Category.assoc, hπ, ← Category.assoc, Category.assoc i, inv_base v, hi,
      Category.assoc u, (D.extend L).over, ← Category.assoc u, hb, Category.assoc]
    exact congrArg (r ≫ ·) (point_over v x).symm

end Symmetric
end
end ConjectureE.Transfer
