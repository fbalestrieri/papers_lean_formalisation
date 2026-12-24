import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.GroupTheory.CosetCover

/-! # A common affine chart over the ground field

Every finite support on a projective variety over an infinite field fits
in one hyperplane complement. The points can have arbitrary residue fields.
In particular, applying the construction to their images after a field
extension selects a chart defined over the original field.
-/
open CategoryTheory AlgebraicGeometry MvPolynomial
namespace ConjectureEGeometry.SymmetricPowerCharts
noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k σ : Type u} [Field k]
local notation "gr" => homogeneousSubmodule σ k

private theorem variables_span_irrelevant : (HomogeneousIdeal.irrelevant gr).toIdeal ≤
    Ideal.span (Set.range (X : σ → MvPolynomial σ k)) := by
  apply (HomogeneousIdeal.toIdeal_irrelevant_le gr).mpr
  intro d hd f hf
  change f.IsHomogeneous d at hf
  change f ∈ Ideal.span _
  rw [← Set.image_univ]
  apply mem_ideal_span_X_image.mpr
  intro a ha
  have nonzero : a ≠ 0 := by
    rintro rfl
    have e := hf (mem_support_iff.mp ha)
    simp at e
    omega
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr nonzero
  exact ⟨j, Set.mem_univ _, Finsupp.mem_support_iff.mp hj⟩

private theorem variable_outside (x : Proj gr) : ∃ j, (X j : MvPolynomial σ k) ∉ x.asHomogeneousIdeal.toIdeal := by
  by_contra! h
  exact x.not_irrelevant_le (variables_span_irrelevant.trans (Ideal.span_le.mpr (Set.range_subset_iff.mpr h)))

variable [Infinite k] {J : Type*} [Finite J]

theorem exists_linear_chart (z : J → Proj gr) :
    ∃ h : gr 1, ∀ j, z j ∈ Proj.basicOpen gr h.val := by
  classical
  by_contra! bad
  let V (j : J) : Subspace k (gr 1) :=
    ((z j).asHomogeneousIdeal.toIdeal.restrictScalars k).comap (gr 1).subtype
  have cover : ⋃ j, (V j : Set (gr 1)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro h
    obtain ⟨j, hj⟩ := bad h
    exact Set.mem_iUnion.mpr ⟨j, by simpa only [Proj.mem_basicOpen, not_not] using hj⟩
  obtain ⟨j, top⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ cover
  obtain ⟨i, hi⟩ := variable_outside (z j)
  exact hi (show (⟨X i, isHomogeneous_X k i⟩ : gr 1) ∈ V j from top ▸ Submodule.mem_top)

/-- The hyperplane is chosen over k even for a finite collection of points
of a scalar extension, by taking their images under the projection f. -/
theorem exists_common_affine {W Y : Scheme.{u}} (i : W ⟶ Proj gr) [IsClosedImmersion i]
    (f : Y ⟶ W) (z : J → Y) :
    ∃ h : gr 1, IsAffineOpen (i ⁻¹ᵁ Proj.basicOpen gr h.val) ∧ ∀ j, f (z j) ∈ i ⁻¹ᵁ Proj.basicOpen gr h.val := by
  obtain ⟨h, avoids⟩ := exists_linear_chart (fun j => i (f (z j)))
  exact ⟨h, (Proj.isAffineOpen_basicOpen gr h.val h.property (by decide : 0 < 1)).preimage i, avoids⟩

end
end ConjectureEGeometry.SymmetricPowerCharts
