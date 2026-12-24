import Transfer.SymmetricFibreBaseChange
import ConjectureEGeometry.AuxiliaryPointFibre

/-! Local comparison for the marked resolution after any number field extension. -/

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
variable (v : Place L) [Algebra k v.FieldAt] [IsScalarTower k L v.FieldAt]

local notation "F" => v.FieldAt
local notation "e" => iteratedExtensionIso L F p

omit [NumberField k] in
theorem marked_class (x : RationalPoint (Adelic.over (s₁) v))
    {y : space F ⟶ (W).toScheme} {Z : Finset (ClosedPoint (extended F p))}
    (hy : x.val ≫ ZeroCycle.projection F (s₁) ≫ ZeroCycle.projection L M.s = y ≫ M.o)
    (B : MarkedCycleFibre p (i := i) F m l y Z) :
    letI := LocallyOfFiniteType.jacobsonSpace (ConjectureEGeometry.ZeroCycles.extensionStructure F
      (ConjectureEGeometry.ZeroCycles.extensionStructure L p))
    (M.diagram.extend L).atPlace v (pointClass v (s₁) x.val x.property) =
      localClass (p₁) v (push (e).inv (reduced Z)) := by
  let g := graphInChart p l M.s M.o M.ho
  let c := (g ≫ productMap M.s p M.o).toImage
  have hc : c ≫ M.diagram.right = configurationEvaluation p (i := i) l := by
    change _ ≫ (g ≫ productMap M.s p M.o).imageι ≫ pullback.snd M.s p = _
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, Category.assoc, productMap_snd,
      graphInChart_evaluation]
  obtain ⟨b, hb, he⟩ := B.exists_marked_cartesian
  let r := toBase F B.ring
  have cart : IsPullback (b ≫ c) r M.diagram.left
      (x.val ≫ ZeroCycle.projection F (s₁) ≫ ZeroCycle.projection L M.s) := by
    rw [hy]
    exact hb.paste_horiz M.square
  have eq : B.immersion ≫ ZeroCycle.projection F p = (b ≫ c) ≫ M.diagram.right := by
    rw [Category.assoc, hc]
    exact he.symm
  letI := LocallyOfFiniteType.jacobsonSpace (ConjectureEGeometry.ZeroCycles.extensionStructure F p)
  letI := LocallyOfFiniteType.jacobsonSpace (ConjectureEGeometry.ZeroCycles.extensionStructure F
    (ConjectureEGeometry.ZeroCycles.extensionStructure L p))
  letI := LocallyOfFiniteType.jacobsonSpace (structureMap F p)
  rw [at_point_iteratedExtension v M.diagram x r _ cart B.immersion B.immersion_over eq, push_comp]
  have h : specPoint F = ConjectureEGeometry.ZeroCycles.Localization.fieldPoint F :=
    Subtype.ext (Subsingleton.elim _ _)
  have heq : push B.immersion (pullCycles r (point (specPoint F))) = reduced Z := by
    rw [push_eq_pushforward, h]
    exact ((congrArg (ConjectureEGeometry.ZeroCycles.pushforward B.immersion)
      (ConjectureEGeometry.Incidence.pull_field_algebra (k := F) (A := B.ring))).trans
      (ConjectureEGeometry.Incidence.push_fibreCycle_embedded B.immersion)).trans B.cycle_eq
  exact congrArg (localClass (p₁) v) (congrArg (push (e).inv) heq)

omit [NumberField k] in
theorem point_congr (D : FlatDiagram q p) (L : Type) [Field L] [NumberField L] [Algebra k L]
    (w : Place L) (t : Points (structureMap L q))
    (x : RationalPoint (Adelic.over (structureMap L q) w)) {N : ℕ}
    (h : ModN.mkQ N (RationalPoint.cls _ x) = ModN.mkQ N (RationalPoint.cls _ (t w))) :
    ModN.mkQ N ((D.extend L).atPlace w (targets _ t w)) =
      ModN.mkQ N ((D.extend L).atPlace w (pointClass w _ x.val x.property)) := by
  exact congrArg (reduceMap (dvd_refl N)
    (((D.extend L).atPlace w).comp (Adelic.quotient (structureMap L q) w))) h.symm

end Symmetric
end
end ConjectureE.Transfer
