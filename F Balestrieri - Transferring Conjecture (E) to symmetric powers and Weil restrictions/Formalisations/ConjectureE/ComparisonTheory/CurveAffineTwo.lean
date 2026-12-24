import ConjectureE.ComparisonTheory.CurveLine

/-! # Smoothness of the complex affine line -/

namespace ConjectureE.ComparisonTheory.Curve
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 500000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Topology Filter
open ConjectureE.GeometricCohomology Node Node.Cohomology Node.Excision Node.Subdivision
open scoped Simplicial unitInterval
attribute [local instance high] Submodule.module Submodule.Quotient.module

open AlgebraicGeometry CategoryTheory.Limits ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open Jet.Analytification

variable {X Y S T U V W : Scheme.{0}} {p : X ⟶ Spec CField}
    {q : Y ⟶ Spec CField} {m n : ℕ}

theorem line_smooth : Smooth lineMap :=
  (HasRingHomProperty.Spec_iff (P := @Smooth)
    (φ := CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))).mpr
      (RingHom.smooth_algebraMap.mpr (show Algebra.Smooth ℂ (Polynomial ℂ) from
        ⟨inferInstance,inferInstance⟩))

end
end ConjectureE.ComparisonTheory.Curve
