import ConjectureE.SpreadCover.GenericLocalizations

/-! # The normalization square on affine opens -/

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

variable {T X Y : Scheme.{0}} (f : T ⟶ X) (j : X ⟶ Y)
  [IsFinite f] [IsAffineHom j]

omit [IsFinite f] in
theorem open_chart (U : Y.Opens) (h : IsAffineOpen U) :
    IsPullback (Spec.map (j.app U)) (h.preimage j).fromSpec h.fromSpec j := by
  refine IsOpenImmersion.isPullback _ _ _ _ ?_ ?_
  · rw [Scheme.Hom.app_eq_appLE]
    exact (IsAffineOpen.SpecMap_appLE_fromSpec j h (h.preimage j) _).symm
  · rw [IsAffineOpen.opensRange_fromSpec,IsAffineOpen.opensRange_fromSpec]

end
end ConjectureE.SpreadCover
