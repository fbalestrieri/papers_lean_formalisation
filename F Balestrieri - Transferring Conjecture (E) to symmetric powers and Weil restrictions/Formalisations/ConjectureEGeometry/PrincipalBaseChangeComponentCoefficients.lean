import ConjectureEGeometry.PrincipalBaseChangeComponents

/-! # Closed-point coefficients of component pushforwards

A closed immersion has residue-field multiplicity one. The pushforward
retains each coefficient on its image and has zero coefficient elsewhere.
-/

open AlgebraicGeometry CategoryTheory
open ConjectureEGeometry.ZeroCycles
namespace ConjectureEGeometry.PrincipalBaseChange
noncomputable section
universe u

variable {Z : Scheme.{u}} (j : irreducibleComponents Z) (y : ClosedPoint Z)

/-- The same closed point, viewed on a reduced component containing it. -/
def closedComponentPoint (hy : y.val ∈ j.val) : ClosedPoint (componentScheme j) := by
  let x : componentScheme j := ⟨y.val, hy⟩
  refine ⟨x, mem_closedPoints_iff.mpr ?_⟩
  have heq : (componentι j) ⁻¹' ({y.val} : Set Z) = {x} := by
    ext z
    change componentι j z = componentι j x ↔ z = x
    exact (componentι j).isClosedEmbedding.injective.eq_iff
  rw [← heq]
  exact (mem_closedPoints_iff.mp y.property).preimage (componentι j).continuous

open Classical in
private theorem coeff_generator {X : Scheme.{u}} (x v : ClosedPoint X) :
    FreeAbelianGroup.coeff x (point v) = if v = x then 1 else 0 := by
  simp [FreeAbelianGroup.coeff, point, Finsupp.single_apply]

open Classical in
/-- Coefficient at an ambient closed point of the pushforward of any cycle
on a reduced component. -/
theorem coeff_pushforward_component (z : ZeroCycles.Cycle (componentScheme j)) :
    FreeAbelianGroup.coeff y (pushforward (componentι j) z) =
      if hy : y.val ∈ j.val then FreeAbelianGroup.coeff (closedComponentPoint j y hy) z else 0 := by
  classical
  by_cases hy : y.val ∈ j.val
  · rw [dif_pos hy]
    suffices h : (FreeAbelianGroup.coeff y).comp (pushforward (componentι j)) =
        FreeAbelianGroup.coeff (closedComponentPoint j y hy) from DFunLike.congr_fun h z
    apply FreeAbelianGroup.lift_ext
    intro x
    change FreeAbelianGroup.coeff y (pushforward _ (point x)) = FreeAbelianGroup.coeff _ (point x)
    rw [pushforward_point, Localization.multiplicity_closedImmersion, one_smul, coeff_generator, coeff_generator]
    have he : imagePoint (componentι j) x = y ↔ x = closedComponentPoint j y hy := by
      constructor
      · intro h
        apply Subtype.ext
        apply (componentι j).isClosedEmbedding.injective
        exact congrArg (fun u : ClosedPoint Z => u.val) h
      · rintro rfl
        rfl
    simp only [he]
  · rw [dif_neg hy]
    suffices h : (FreeAbelianGroup.coeff y).comp (pushforward (componentι j)) = 0 from DFunLike.congr_fun h z
    apply FreeAbelianGroup.lift_ext
    intro x
    change FreeAbelianGroup.coeff y (pushforward _ (point x)) = 0
    rw [pushforward_point, Localization.multiplicity_closedImmersion, one_smul, coeff_generator, if_neg]
    intro h
    apply hy
    rw [← h]
    exact x.val.property

end
end ConjectureEGeometry.PrincipalBaseChange
