import Transfer.SymmetricPositive
import Transfer.SymmetricNaturality

/-! # Lemma 3.3(i) and the restriction formula in (ii)
The morphism to the quotient of Brauer groups is induced by the
unramified trace itself. No arithmetic finiteness is assumed. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ProjectiveQuotient
open ConjectureEGeometry.WeilEvaluation
open scoped TensorProduct
namespace ConjectureE.Transfer
open ZeroCycle Adelic Brauer Lifting Adelic.Arithmetic GeometricModels SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 600000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra MarkedCycleFibre.algebra
  MarkedCycleFibre.finite MarkedCycleFibre.closed ZeroCycle.finite_over_base

variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  {X Y : Scheme.{0}} {p : X ⟶ space k} {q : Y ⟶ space k} [IsProper p]
open ConjectureEGeometry.AuxiliaryIncidence ConjectureEGeometry.CorrespondenceCycles
open ConjectureEGeometry.FlatCurvePullback
namespace Symmetric

variable {σ : Type} {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)}
  [IsClosedImmersion i] {m : ℕ} {l : Fin m} (M : MarkedResolution p i l)

local notation "W" => globalConfiguration p (i := i) (Fin m)
local notation "p₁" => structureMap L p
local notation "s₁" => structureMap L M.s

local notation "c₀" => configurationStructure p (i := i) (Fin m)
local notation "q₁" => structureMap L q

variable (C : Bridge (configurationStructure p (i := i) (Fin m)) q)
    (hp : Variety p) (hq : Variety q)
    (ht : ∀ n : ℕ, 0 < n → ∀ x : Pic.H (geometricSpace p), n • x = 0 → x = 0)
    (L) [Module.Finite k L]

/-- Lemma 3.3(i) for positive-dimensional X. The restriction is the marked finite étale trace and
the induced map of Brauer groups modulo constants is an isomorphism. -/
theorem lemma_3_3_i (l : Fin m) (dim : 1 ≤ topologicalKrullDim X) :
    (∀ b, brauerPullback (C.change L).right (unramified L C hp hq ht l b) =
      brauerPullback (C.change L).left (((configurationDiagram p (i := i) l).extend L).trace b)) ∧
    ∃ e : ModuloConstants (p₁) ≃+ ModuloConstants (q₁), ∀ b,
      e (modConstants (p₁) b) = modConstants (q₁) (unramified L C hp hq ht l b) := by
  refine ⟨unramified_open L C hp hq ht l, ?_⟩
  let D := resolution C hp l
  let B := (via D C.left C.right C.comm).change L
  haveI := hp.integral p
  haveI := hp.smooth
  obtain ⟨d,hd⟩ := SmoothDimension.global_dimension p
  have hd' : 1 ≤ d := by
    rw [SmoothDimension.field_dimension (n := d) p] at dim
    exact_mod_cast dim
  have hv := ProjectiveSpace.variety_extension D.s D.variety (toBase k L)
  haveI : IsIntegral (extended L D.s) := hv.integral _
  have h := SymmetricTrace.trace_positive_over D hp (first_of_picard hp ht) (config_nonempty C) hd' L
  let e := B.compareModulo hv (ProjectiveSpace.variety_extension q hq (toBase k L))
    (first_extend (first_marked D hp (first_of_picard hp ht) (config_nonempty C)))
  exact ⟨(AddEquiv.ofBijective (D.diagram.extend L).traceModulo h).trans e, fun _ => rfl⟩

/-- Lemma 3.3(ii), compatibility for a finite extension K of L.
The source and target are the direct K-models. -/
theorem lemma_3_3_ii_restrict (l : Fin m)
    (K : Type) [Field K] [NumberField K] [Algebra k K] [Algebra L K] [IsScalarTower k L K]
    [Module.Finite L K] [Module.Finite k K] (b : Br (extended L p)) :
    brauerPullback (project L K q) (unramified L C hp hq ht l b) =
      unramified K C hp hq ht l (brauerPullback (project L K p) b) := by
  let D := resolution C hp l
  let B := via D C.left C.right C.comm
  have hz := first_marked D hp (first_of_picard hp ht) (config_nonempty C)
  refine (B.compare_project K D.variety hq (first_extend (L := L) hz)
    (first_extend (L := K) hz) ((D.diagram.extend L).trace b)).trans ?_
  exact congrArg (identification K D C hp hq ht) (trace_restrictScalars L K D.diagram b)

end Symmetric
end
end ConjectureE.Transfer
