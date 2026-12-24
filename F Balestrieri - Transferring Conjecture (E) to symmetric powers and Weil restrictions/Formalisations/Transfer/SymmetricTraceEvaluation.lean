import Transfer.SymmetricIsomorphism
import Transfer.SymmetricComparisonPoint
import Transfer.SymmetricBijection
import Transfer.SymmetricField

/-! # Lemma 3.3(ii), evaluation over an arbitrary field extension
On a K-point of the given common open, the trace evaluates to the
sum of corestrictions over the support of the configuration cycle. -/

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

open ConjectureEGeometry.BrauerFibreTrace

theorem reduced_support (Z : Finset (ClosedPoint X)) : (reduced Z).support = Z := by
  classical
  ext x
  rw [FreeAbelianGroup.mem_support_iff, Configuration.reduced_coeff]
  simp

/-- Lemma 3.3(ii). K may be any extension of L. The two equalities
identify the evaluation on Y, evaluation on Λ, and the sum over its support. -/
theorem lemma_3_3_ii_evaluate (l : Fin m) (b : Br (extended L p))
    (K : Type) [Field K] [Algebra k K] [Algebra L K] [IsScalarTower k L K]
    (y : space K ⟶ C.obj) (hy : y ≫ C.left ≫ (c₀) = toBase k K) :
    letI : CharZero K := charZero_of_injective_ringHom (algebraMap L K).injective
    let u : Configuration.Points p i m K := ⟨y ≫ C.left, (Category.assoc ..).trans hy⟩
    let z := (Configuration.Λ l u).val
    let α := brauerPullback (project L K p) b
    brauerPullback (liftPoint q (y ≫ C.right) (by rw [Category.assoc, C.comm, hy]))
      (brauerPullback (project L K q) (unramified L C hp hq ht l b)) =
        eval (structureMap K p) z α ∧
    eval (structureMap K p) z α =
      ∑ x ∈ z.support, fieldTransfer (residueMap (structureMap K p) x.val)
        (residueMap_finite (structureMap K p) x)
        (brauerPullback ((extended K p).fromSpecResidueField x.val) α) := by
  haveI : CharZero K := charZero_of_injective_ringHom (algebraMap L K).injective
  intro u z α
  obtain ⟨Z,hZ,⟨F⟩⟩ := Configuration.Λ_has_fibre l u
  have equ : z = reduced Z := hZ.symm
  rw [equ, reduced_support]
  refine ⟨?_, reduced_eval_sum (structureMap K p) Z α⟩
  let D := resolution C hp l
  let B := via D C.left C.right C.comm
  have hz := first_extend (L := L)
    (first_marked D hp (first_of_picard hp ht) (config_nonempty C))
  have hy' : y ≫ B.left ≫ D.s = toBase k K := by
    change y ≫ (C.left ≫ D.o) ≫ D.s = _
    rw [Category.assoc C.left, D.ho, hy]
  obtain ⟨w, hw, hw', h⟩ := B.compare_point K D.variety hq hz y hy'
  have hu : w ≫ ZeroCycle.projection L D.s = u.val ≫ D.o :=
    hw.trans (Category.assoc y C.left D.o).symm
  exact (h ((D.diagram.extend L).trace b)).trans (marked_field_evaluation D w hu hw' F b)

end Symmetric
end
end ConjectureE.Transfer
