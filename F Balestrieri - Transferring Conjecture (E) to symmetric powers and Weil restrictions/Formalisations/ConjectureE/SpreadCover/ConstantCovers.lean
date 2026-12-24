import ConjectureE.SpreadCover.CompletionSquare

/-! # Geometric sections of étale covers of a constant variety -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ConjectureEGeometry ChowFiniteOrder
open scoped nonZeroDivisors
namespace ConjectureE.SpreadCover
open CurveMap Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

variable {k K Ω : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field K] [Field Ω] [IsAlgClosed Ω] {X Y T Z : Scheme.{0}}
    {q : Y ⟶ space k} [Smooth q] [IsProper q] [GeometricallyIntegral q]
    {s : space K ⟶ space k} {a : X ⟶ space K} {i : X ⟶ Y} (h : IsPullback i a q s)

omit [CharZero k] [IsAlgClosed k] in
theorem field_point (b : T ⟶ space K) [LocallyOfFiniteType b] [Nonempty T]
    (e : space Ω ⟶ space K) : ∃ t : space Ω ⟶ T, t ≫ b = e := by
  let d := pullback.snd b e
  haveI : Nonempty ↥(pullback b e) := by
    obtain ⟨z,-⟩ := Scheme.Pullback.exists_preimage_pullback (Classical.arbitrary T)
      (IsLocalRing.closedPoint Ω) (Subsingleton.elim (b _) (e _))
    exact ⟨z⟩
  haveI := LocallyOfFiniteType.jacobsonSpace d
  obtain ⟨x,hx⟩ := (dense_iff_closure_eq.mpr (closure_closedPoints (X := ↥(pullback b e)))).nonempty
  let t := pointOfClosedPoint d x hx
  refine ⟨t ≫ pullback.fst b e,?_⟩
  rw [Category.assoc,pullback.condition,← Category.assoc,show t ≫ d = 𝟙 _ from
    pointOfClosedPoint_comp ..,Category.id_comp]

end
end ConjectureE.SpreadCover
