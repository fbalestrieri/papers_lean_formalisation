import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! # Lifting a field-valued point to a closed subscheme -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.Disc
noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {L : Type} [Field L] {X Y : Scheme.{0}} (u : Spec (.of L) ⟶ X)

theorem factor_at (x : X) (h : u (IsLocalRing.closedPoint L) = x) :
    ∃ φ : X.residueField x ⟶ CommRingCat.of L, Spec.map φ ≫ X.fromSpecResidueField x = u := by
  subst x
  exact ⟨_,Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField L X u⟩

/-- A field-valued point with image in a closed subscheme factors through it. -/
theorem lift_field (j : Y ⟶ X) [IsClosedImmersion j] (u : Spec (.of L) ⟶ X)
    (h : u (IsLocalRing.closedPoint L) ∈ Set.range j) :
    ∃ b : Spec (.of L) ⟶ Y, b ≫ j = u := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨φ,hφ⟩ := factor_at u _ hy.symm
  have surj : Function.Surjective (j.residueFieldMap y) := by
    have H : Function.Surjective (X.residue (j y) ≫ j.residueFieldMap y) := by
      rw [Scheme.residue_residueFieldMap]
      exact (Y.residue_surjective _).comp (j.stalkMap_surjective _)
    intro a
    obtain ⟨b,hb⟩ := H a
    exact ⟨X.residue _ b,hb⟩
  haveI : IsIso (j.residueFieldMap y) := (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨(j.residueFieldMap y).hom.injective,surj⟩
  refine ⟨Spec.map (inv (j.residueFieldMap y) ≫ φ) ≫ Y.fromSpecResidueField y,?_⟩
  rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Category.assoc, ← Spec.map_comp, IsIso.hom_inv_id_assoc,hφ]

end
end ConjectureE.Disc
