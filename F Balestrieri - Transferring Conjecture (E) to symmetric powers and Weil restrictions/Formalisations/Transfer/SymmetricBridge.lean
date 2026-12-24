import Transfer.SymmetricComparison
import Transfer.SymmetricChoice

/-! The configuration space and a prescribed common open after extension of scalars. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ProjectiveQuotient
open ConjectureEGeometry.WeilEvaluation
open scoped TensorProduct
namespace ConjectureE.Transfer
open ZeroCycle Adelic Brauer Lifting Adelic.Arithmetic GeometricModels SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 25000
set_option maxHeartbeats 300000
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

def via (ha : a ≫ q = j ≫ configurationStructure p (i := i) (Fin m)) : Bridge M.s q where
  obj := U
  inhabited := inferInstanceAs (Nonempty U)
  left := j ≫ M.o
  right := a
  leftOpen := inferInstanceAs (IsOpenImmersion (j ≫ M.o))
  rightOpen := inferInstanceAs (IsOpenImmersion a)
  comm := by rw [Category.assoc, M.ho, ha]

omit [NumberField k] [NumberField L] [IsProper p] [IsProper q] in
theorem via_left : ((via M j a ha).change L).left ≫ ZeroCycle.projection L M.s =
    ZeroCycle.projection L ((j ≫ M.o) ≫ M.s) ≫ j ≫ M.o :=
  (via M j a ha).change_left (L := L)

omit [NumberField k] [NumberField L] [IsProper p] [IsProper q] in
theorem via_right : ((via M j a ha).change L).right ≫ ZeroCycle.projection L q =
    ZeroCycle.projection L ((j ≫ M.o) ≫ M.s) ≫ a :=
  (via M j a ha).change_right (L := L)

omit [NumberField k] in
theorem local_matching (v : Place L) [Algebra k v.FieldAt] [IsScalarTower k L v.FieldAt]
    (w : RationalPoint (Adelic.over (s₁) v)) (u : space v.FieldAt ⟶ (W).toScheme)
    (hu : w.val ≫ ZeroCycle.projection v.FieldAt (s₁) ≫ ZeroCycle.projection L M.s = u ≫ M.o)
    (n : ℕ+) :
    ∃ C : LocalData M v w n, C.y = w ∧ C.u = u := by
  have hv : u ≫ configurationStructure p (i := i) (Fin m) = toBase k v.FieldAt := by
    rw [← M.ho, ← Category.assoc, ← hu]
    exact point_iteratedExtension v w
  obtain ⟨Z, hd, ⟨B⟩⟩ := configuration_support (p := p) (i := i) l u hv
  exact ⟨⟨w, u, hu, Z, B, hd, rfl⟩, rfl, rfl⟩

end Symmetric
end
end ConjectureE.Transfer
