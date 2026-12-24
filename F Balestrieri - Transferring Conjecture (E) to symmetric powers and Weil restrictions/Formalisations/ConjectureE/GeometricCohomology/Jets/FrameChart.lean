import ConjectureE.GeometricCohomology.Jets.EtaleChart
import ConjectureE.GeometricCohomology.Jets.Frame

/-! # Analytic differentiation in a frame of Kähler differentials -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open Topology Filter CategoryTheory AlgebraicGeometry
open ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
namespace Analytification
variable {X Y S T : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

variable {m : ℕ} [Algebra ℂ A]

theorem frame_chart [h : Algebra.IsStandardSmoothOfRelativeDimension m ℂ A]
    (F : Frame ℂ A m) (e : A →ₐ[ℂ] ℂ) : Nonempty (CoordinateChart F.t e) := by
  apply etale_coordinates
  apply (HasRingHomProperty.Spec_iff (P := @Etale)
    (φ := CommRingCat.ofHom (MvPolynomial.aeval (R := ℂ) F.t).toRingHom)).mp
  apply (Etale.iff_smoothOfRelativeDimension_zero _).mpr
  apply dimension_of_coordinates F.t F.diff F.diff_t
  rw [zero_add]
  exact SmoothDimension.standard_map _ ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap m).mpr h)

end Analytification

end
end ConjectureE.GeometricCohomology.Jet
