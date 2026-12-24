import ConjectureEGeometry.PrincipalBaseChangeStalks
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! # Flatness and support under extension of the ground field

The projection from the scalar extension is flat. A localized zero-cycle has
coefficient zero at every closed point whose image under this projection is
not closed.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped Classical
namespace ConjectureEGeometry.PrincipalBaseChange
open PrincipalOrders ZeroCycles ZeroCycles.Localization
noncomputable section
universe u
attribute [local instance] specializationOrder

variable {K : Type u} [Field K] [CharZero K] (F : Type u) [Field F] [Algebra K F]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p]

/-- No generator indexed by a closed point downstairs contributes a point above a nonclosed point. -/
theorem coeff_localize_nonclosed (y : ClosedPoint (scalarExtension F p))
    (hy : ¬IsClosed {extensionProjection F p y.val}) (z : ZeroCycles.Cycle X) :
    FreeAbelianGroup.coeff y (localize F p z) = 0 := by
  suffices hh : (FreeAbelianGroup.coeff y).comp (localize F p) = 0 from DFunLike.congr_fun hh z
  apply FreeAbelianGroup.lift_ext
  intro a
  change FreeAbelianGroup.coeff y (localize F p (point a)) = 0
  rw [localize_point]
  letI : Algebra K (X.residueField a.val) := (baseFieldMap p a).hom.toAlgebra
  letI : Module.Finite K (X.residueField a.val) := baseFieldMap_finite p a
  letI := isClosed_singleton_iff_isClosedImmersion.mp a.property
  change FreeAbelianGroup.coeff y (fibreCycle (L := X.residueField a.val) F p (X.fromSpecResidueField a.val) (Spec.map_preimage _).symm) = _
  have ne : extensionProjection F p y.val ≠ a.val := fun eq => hy (eq ▸ a.property)
  rw [coeff_fibreCycle, Scheme.fromSpecResidueField_apply, if_neg ne]

instance projection_flat : Flat (extensionProjection F p) := by
  letI : Flat (fieldExtensionMap (K := K) F) := HasRingHomProperty.Spec_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  exact inferInstanceAs (Flat (pullback.fst p (fieldExtensionMap F)))

end
end ConjectureEGeometry.PrincipalBaseChange
