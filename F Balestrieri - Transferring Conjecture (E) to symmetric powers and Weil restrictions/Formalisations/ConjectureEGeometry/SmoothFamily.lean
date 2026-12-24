import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! # Removing the nonsmooth fibres of a marked family

The parameter open is the complement of the proper image of the
nonsmooth locus. On that open smoothness of the entire family is proved
from the stalk criterion. A smooth fibre in this statement means that
the morphism is smooth at each point over the specified parameter.
-/
open CategoryTheory AlgebraicGeometry
namespace ConjectureEGeometry.MarkedCurves
universe u
variable {C B : Scheme.{u}} (q : C ⟶ B) [IsProper q] [LocallyOfFinitePresentation q]

def goodParameters : B.Opens :=
  ⟨(q '' ((q.smoothLocus : Set C)ᶜ))ᶜ, (q.isClosedMap _ q.smoothLocus.isOpen.isClosed_compl).isOpen_compl⟩

theorem parameter_is_good (b : B) : b ∈ goodParameters q ↔ ∀ x : C, q x = b → x ∈ q.smoothLocus := by
  change (¬ ∃ x ∈ ((q.smoothLocus : Set C)ᶜ), q x = b) ↔ _
  constructor
  · intro no x over
    by_contra bad
    exact no ⟨x, bad, over⟩
  · rintro all ⟨x, bad, over⟩
    exact bad (all x over)

theorem smooth_over_good : Smooth (q ∣_ goodParameters q) := by
  let U := goodParameters q
  let V := q ⁻¹ᵁ U
  have smooth : Smooth (V.ι ≫ q) := by
    apply Scheme.Hom.smoothLocus_eq_top_iff.mp
    rw [← Scheme.Hom.preimage_smoothLocus_eq, ← top_le_iff]
    intro x _
    exact (parameter_is_good q (q x.val)).mp x.property x.val rfl
  apply MorphismProperty.of_postcomp (W := @Smooth) (W' := @IsOpenImmersion) (q ∣_ U) U.ι inferInstance
  rwa [morphismRestrict_ι]

end ConjectureEGeometry.MarkedCurves
