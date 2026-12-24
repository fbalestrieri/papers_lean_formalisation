import Transfer.SymmetricMarked

/-! # Evaluation of the symmetric trace after extending the constants

For fields k ⊆ L ⊆ K, evaluate a trace defined over L at a K-point.
The resulting class in Br(K) is the evaluation on the marked fibre.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ProjectiveQuotient
open ConjectureEGeometry.WeilEvaluation ConjectureEGeometry.BrauerFibreTrace
namespace ConjectureE.Transfer.Symmetric
open ZeroCycle Adelic Brauer Lifting Adelic.Arithmetic GeometricModels SheafLift
open ConjectureEGeometry.AuxiliaryIncidence ConjectureEGeometry.CorrespondenceCycles
open ConjectureEGeometry.FlatCurvePullback
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1250000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra MarkedCycleFibre.algebra
  MarkedCycleFibre.finite MarkedCycleFibre.closed ZeroCycle.finite_over_base flat_over_field

variable {k L K : Type} [Field k] [Field L] [Field K] [Algebra k L] [Algebra L K] [Algebra k K]
  [IsScalarTower k L K] {X Y : Scheme.{0}} {p : X ⟶ space k} {q : Y ⟶ space k}

local notation "p₁" => structureMap L p
local notation "p₂" => structureMap K p
local notation "e" => iteratedExtensionIso L K p
local notation "π" => (Iso.inv (iteratedExtensionIso L K p) ≫ ZeroCycle.projection K (p₁))

/-- The points of a reduced cycle each have multiplicity one. The
evaluation is the sum of the corestrictions from their residue fields. -/
theorem reduced_eval_sum [CharZero K] (q : Y ⟶ space K) [LocallyOfFiniteType q]
    (Z : Finset (ClosedPoint Y)) (b : Br Y) :
    eval q (reduced Z) b =
      ∑ x ∈ Z, fieldTransfer (residueMap q x.val) (residueMap_finite q x)
        (brauerPullback (Y.fromSpecResidueField x.val) b) := by
  change (eval q).flip b (∑ x ∈ Z, point x) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x _
  exact DFunLike.congr_fun (eval_point q x) b

/-- Compute a trace at a field point from a Cartesian description of the
fibre over k. The input class can be any class over L. -/
theorem field_trace (D : FlatDiagram q p) (y : space K ⟶ extended L q)
    (hy : y ≫ structureMap L q = toBase L K)
    {S : Scheme.{0}} (r : S ⟶ space K) [IsFinite r] [Flat r] [LocallyOfFinitePresentation r]
    (d : S ⟶ D.source) (cart : IsPullback d r D.left (y ≫ ZeroCycle.projection L q))
    (i : S ⟶ extended K p) (hi : i ≫ (p₂) = r)
    (he : i ≫ ZeroCycle.projection K p = d ≫ D.right) (b : Br (extended L p)) :
    brauerPullback y ((D.extend L).trace b) =
      finiteFlatBrauerTrace r (brauerPullback i (brauerPullback π b)) := by
  have inv₁ : (e).inv ≫ structureMap K (p₁) = (p₂) := by
    rw [Iso.inv_comp_eq]
    exact (iteratedExtensionIso_structure L K p).symm
  have inv₂ : (e).inv ≫ ZeroCycle.projection K (p₁) ≫ ZeroCycle.projection L p =
      ZeroCycle.projection K p := by
    rw [Iso.inv_comp_eq]
    exact (iteratedExtensionIso_projection L K p).symm
  have sq := (extendMap_square L (D.left ≫ q) q D.left rfl).flip
  let u := sq.lift d (r ≫ y) (cart.w.trans (Category.assoc ..).symm)
  have hu : u ≫ ZeroCycle.projection L (D.left ≫ q) = d := sq.lift_fst ..
  have hb : u ≫ (D.extend L).left = r ≫ y := sq.lift_snd ..
  have h : IsPullback u r (D.extend L).left y := cart.of_right' sq
  have h' : (i ≫ (e).inv) ≫ ZeroCycle.projection K (p₁) = u ≫ (D.extend L).right := by
    apply pullback.hom_ext
    · change _ ≫ ZeroCycle.projection L p = (_ ≫ extendMap L _ _ _ D.over) ≫ ZeroCycle.projection L p
      rw [Category.assoc, Category.assoc i, inv₂, he,
        Category.assoc, extendMap_fst, ← Category.assoc u, hu]
    · change _ ≫ (p₁) = _ ≫ (p₁)
      have hπ : ZeroCycle.projection K (p₁) ≫ (p₁) =
          structureMap K (p₁) ≫ toBase L K := pullback.condition
      rw [Category.assoc, hπ, ← Category.assoc, Category.assoc i, inv₁, hi,
        Category.assoc u, (D.extend L).over, ← Category.assoc u, hb, Category.assoc, hy]
  refine (finiteFlatBrauerTrace_baseChange _ h
    (brauerPullback (D.extend L).right b)).trans ?_
  rw [Category.assoc] at h'
  have eq := congrArg brauerPullback h'
  rw [brauerPullback_comp i _,brauerPullback_comp u _] at eq
  exact congrArg (finiteFlatBrauerTrace r) (DFunLike.congr_fun eq.symm b)

variable [CharZero K] [IsProper p] {σ : Type}
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)}
    [IsClosedImmersion i] {m : ℕ} {l : Fin m} (M : MarkedResolution p i l)

local notation "W" => globalConfiguration p (i := i) (Fin m)

/-- Lemma 3.3(ii), evaluation on the marked model. Neither finite
generation nor algebraicity of K over L is required. -/
theorem marked_field_evaluation (y : space K ⟶ extended L M.s)
    {u : space K ⟶ (W).toScheme} {Z : Finset (ClosedPoint (extended K p))}
    (hy : y ≫ ZeroCycle.projection L M.s = u ≫ M.o)
    (hy' : y ≫ structureMap L M.s = toBase L K)
    (B : MarkedCycleFibre p (i := i) K m l u Z) (b : Br (extended L p)) :
    brauerPullback y ((M.diagram.extend L).trace b) =
      eval (p₂) (reduced Z) (brauerPullback π b) := by
  let g := graphInChart p l M.s M.o M.ho
  let c := (g ≫ productMap M.s p M.o).toImage
  have hc : c ≫ M.diagram.right = configurationEvaluation p (i := i) l := by
    change _ ≫ (g ≫ productMap M.s p M.o).imageι ≫ pullback.snd M.s p = _
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, Category.assoc, productMap_snd,
      graphInChart_evaluation]
  obtain ⟨a, ha, he⟩ := B.exists_marked_cartesian
  let r := toBase K B.ring
  have cart : IsPullback (a ≫ c) r M.diagram.left (y ≫ ZeroCycle.projection L M.s) := by
    rw [hy]
    exact ha.paste_horiz M.square
  have eq : B.immersion ≫ ZeroCycle.projection K p = (a ≫ c) ≫ M.diagram.right := by
    rw [Category.assoc, hc]
    exact he.symm
  rw [field_trace M.diagram y hy' r _ cart B.immersion B.immersion_over eq,
    ← eval_pull_field]
  letI := LocallyOfFiniteType.jacobsonSpace (ConjectureEGeometry.ZeroCycles.extensionStructure K p)
  have h : specPoint K = ConjectureEGeometry.ZeroCycles.Localization.fieldPoint K :=
    Subtype.ext (Subsingleton.elim _ _)
  have heq : push B.immersion (pullCycles r (point (specPoint K))) = reduced Z := by
    rw [push_eq_pushforward, h]
    exact ((congrArg (ConjectureEGeometry.ZeroCycles.pushforward B.immersion)
      (ConjectureEGeometry.Incidence.pull_field_algebra (k := K) (A := B.ring))).trans
      (ConjectureEGeometry.Incidence.push_fibreCycle_embedded B.immersion)).trans B.cycle_eq
  have hh : B.immersion ≫ ConjectureEGeometry.ZeroCycles.extensionStructure K p = r :=
    B.immersion_over
  rw [← heq]
  exact ((eval_push (ConjectureEGeometry.ZeroCycles.extensionStructure K p) B.immersion _
    (brauerPullback π b)).trans (by rw [eval_structure_congr _ _ hh]; rfl)).symm

end
end ConjectureE.Transfer.Symmetric
