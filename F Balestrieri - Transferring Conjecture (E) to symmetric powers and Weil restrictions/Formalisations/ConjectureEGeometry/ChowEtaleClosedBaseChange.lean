import ConjectureEGeometry.ChowFiniteEtaleFibre

/-! # Coefficients of zero-cycles pushed along a closed immersion

Every closed point on the image lifts to a closed point of the source.
Pushforward preserves its coefficient and gives coefficient zero away from the
image.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureEGeometry.EtaleCurvePullback
open ZeroCycles
noncomputable section
universe u
open Classical
private theorem coeff_point' {S : Scheme.{u}} (w z : ClosedPoint S) :
    FreeAbelianGroup.coeff w (point z) = if z = w then 1 else 0 := by
  change FreeAbelianGroup.toFinsupp (.of z) w = _
  rw [FreeAbelianGroup.toFinsupp_of, Finsupp.single_apply]

variable {C X : Scheme.{u}} (j : C ⟶ X) [IsClosedImmersion j]

theorem coeff_push_on (x : ClosedPoint C) (z : ZeroCycles.Cycle C) :
    FreeAbelianGroup.coeff (imagePoint j x) (pushforward j z) = FreeAbelianGroup.coeff x z := by
  suffices h : (FreeAbelianGroup.coeff (imagePoint j x)).comp (pushforward j) = FreeAbelianGroup.coeff x from
    DFunLike.congr_fun h z
  apply FreeAbelianGroup.lift_ext
  intro y
  change FreeAbelianGroup.coeff _ (pushforward j (point y)) = FreeAbelianGroup.coeff _ (point y)
  have inj : Function.Injective (imagePoint j) := fun _ _ h => Subtype.ext (j.isClosedEmbedding.injective (congrArg Subtype.val h))
  rw [pushforward_point, Localization.multiplicity_closedImmersion, one_smul, coeff_point', coeff_point']
  simp only [inj.eq_iff]

theorem coeff_push_off (y : ClosedPoint X) (hy : y.val ∉ Set.range j) (z : ZeroCycles.Cycle C) :
    FreeAbelianGroup.coeff y (pushforward j z) = 0 := by
  suffices h : (FreeAbelianGroup.coeff y).comp (pushforward j) = 0 from DFunLike.congr_fun h z
  apply FreeAbelianGroup.lift_ext
  intro w
  change FreeAbelianGroup.coeff _ (pushforward j (point w)) = 0
  rw [pushforward_point, Localization.multiplicity_closedImmersion, one_smul, coeff_point', if_neg]
  exact fun h => hy ⟨w.val, congrArg Subtype.val h⟩

theorem closedPointPreimage (y : ClosedPoint X) (hy : y.val ∈ Set.range j) :
    ∃ z : ClosedPoint C, imagePoint j z = y := by
  obtain ⟨z,hz⟩ := hy
  have eq : j ⁻¹' ({y.val} : Set X) = {z} := by
    rw [← hz, ← Set.image_singleton, j.isClosedEmbedding.injective.preimage_image]
  exact ⟨⟨z,mem_closedPoints_iff.mpr (eq ▸ (mem_closedPoints_iff.mp y.property).preimage j.continuous)⟩,
    Subtype.ext hz⟩

end
end ConjectureEGeometry.EtaleCurvePullback
