import ConjectureEGeometry.WeakApproximation
import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber

/-! # Smoothness after base change through an open

A morphism whose image lies in the parameter open factors through that open.
Pulling back the smooth restriction along the resulting map gives a smooth
morphism.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry.Specialization
noncomputable section

namespace ConjectureEGeometry.SmoothBaseChange

/-- Any pullback along a map whose image lies in a smooth parameter open is smooth. -/
theorem smooth_fibre_over_open {C B Y S : Scheme} (q : C ⟶ B) (U : B.Opens) (sm : Smooth (q ∣_ U))
    (s : S ⟶ B) (range : Set.range s ⊆ U) {j : Y ⟶ C} {p : Y ⟶ S} (H : IsPullback j p q s) :
    Smooth p := by
  have contained : Set.range s ⊆ Set.range U.ι := by simpa using range
  let t := IsOpenImmersion.lift U.ι s contained
  have ht : t ≫ U.ι = s := IsOpenImmersion.lift_fac _ _ _
  have H' : IsPullback j p q (t ≫ U.ι) := ht ▸ H
  exact MorphismProperty.of_isPullback (H'.of_right' (isPullback_morphismRestrict q U).flip) sm

end ConjectureEGeometry.SmoothBaseChange
