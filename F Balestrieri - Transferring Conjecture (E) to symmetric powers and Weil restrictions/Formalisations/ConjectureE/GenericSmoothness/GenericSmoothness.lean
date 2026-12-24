import ConjectureE.GenericSmoothness.DifferentialSplitting
import ConjectureEGeometry.SmoothCover
import ConjectureEGeometry.SmoothFamily

/-! # Generic smoothness over characteristic zero

For a morphism to an integral parameter space, smoothness of the total
space over the ground field suffices for smoothness along the generic
fibre. A proper family is then smooth over a nonempty parameter open.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.MarkedCurves ConjectureEGeometry.SmoothBaseChange
namespace ConjectureE.GenericSmoothness
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {k : Type} [Field k] [CharZero k] {C S : Scheme.{0}} [IsIntegral S]
    (q : C ⟶ S) [LocallyOfFinitePresentation q]
    (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [Smooth (q ≫ s)]

include s in
theorem smooth_along_generic (x : C) (hx : q x = genericPoint S) :
    x ∈ q.smoothLocus := by
  have field : IsField (S.presheaf.stalk (q x)) := by
    rw [hx]
    exact Field.toIsField S.functionField
  letI : Field (S.presheaf.stalk (q x)) := field.toField
  let φ : k →+* S.presheaf.stalk (q x) := (s.stalkMap (q x)).hom.comp
    (StructureSheaf.toStalk k (s (q x))).hom
  haveI : CharZero (S.presheaf.stalk (q x)) := charZero_of_injective_ringHom φ.injective
  apply stalk_criterion (LocallyOfFiniteType.stalkMap s (q x))
    (LocallyOfFiniteType.stalkMap q x)
  rw [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp,
    ← Scheme.Hom.mem_smoothLocus, Scheme.Hom.smoothLocus_eq_top]
  exact Set.mem_univ _

include s in
theorem generic_parameters [IsProper q] :
    genericPoint S ∈ goodParameters q :=
  (parameter_is_good q _).mpr (smooth_along_generic q s)

section
variable {R : Type} [CommRing R] [IsDomain R]

theorem principal_smooth_parameters (p : C ⟶ Spec (.of R)) [IsProper p]
    [LocallyOfFinitePresentation p] (r : Spec (.of R) ⟶ Spec (.of k))
    [LocallyOfFiniteType r] [Smooth (p ≫ r)] :
    ∃ F : R, F ≠ 0 ∧ ∀ {V Y : Scheme.{0}} {a : V ⟶ Spec (.of R)}
        {j : Y ⟶ C} {π : Y ⟶ V},
      (∀ v, a v ∈ PrimeSpectrum.basicOpen F) → IsPullback j π p a → Smooth π := by
  have good := generic_parameters p r
  rw [genericPoint_eq_bot_of_affine] at good
  obtain ⟨_, ⟨_, ⟨F, rfl⟩, rfl⟩, base, sub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open good (goodParameters p).isOpen
  refine ⟨F, ?_, ?_⟩
  · exact fun h => base (show F ∈ (⊥ : Ideal R) from Ideal.mem_bot.mpr h)
  intro V Y a j π h H
  exact smooth_fibre_over_open p _ (smooth_over_good p) a (Set.range_subset_iff.mpr fun x => sub (h x)) H

end

end
end ConjectureE.GenericSmoothness
