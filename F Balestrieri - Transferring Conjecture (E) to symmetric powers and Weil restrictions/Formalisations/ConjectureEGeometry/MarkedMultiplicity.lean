import ConjectureEGeometry.MarkedClosureFinite
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! # Reducedness of the scheme-theoretic image

The scheme-theoretic image of a quasi-compact morphism with reduced source is
reduced.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Set
namespace ConjectureEGeometry.CorrespondenceCycles
open ProjectiveQuotient AuxiliaryIncidence
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- The scheme-theoretic image of a quasi-compact map from a reduced
scheme is reduced. -/
theorem schematicImage_reduced {I B : Scheme.{u}} (g : I ⟶ B) [QuasiCompact g] [IsReduced I] :
    IsReduced g.image := by
  haveI : IsSchemeTheoreticallyDominant g.toImage := by
    constructor
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top
      (fun U : B.affineOpens => ⟨g.imageι ⁻¹ᵁ U.val, U.property.preimage _⟩) ?_ fun U => ?_
    · exact g.imageι.iSup_preimage_eq_top (iSup_affineOpens_eq_top B)
    · rw [g.toImage.ker_apply, Scheme.IdealSheafData.ideal_bot]
      exact (RingHom.injective_iff_ker_eq_bot _).mp (g.toImage_app_injective U)
  exact IsSchemeTheoreticallyDominant.isReduced g.toImage

end
end ConjectureEGeometry.CorrespondenceCycles
