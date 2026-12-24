import ConjectureE.BrauerGeometry.PicardSurfaceExponential
import ConjectureE.BrauerGeometry.SurfaceSplit
import ConjectureE.BrauerGeometry.PicardCorrection

/-! # Finite generation of the Picard group of a complex surface with vanishing first Betti number -/

namespace ConjectureE.BrauerGeometry.Picard
theorem surface_finite : SurfaceFinite :=
  surface_of_cocycle (ConjectureE.BrauerGeometry.Surface.cocycle_zero_of_decomposition ConjectureE.BrauerGeometry.Surface.decompose)
end ConjectureE.BrauerGeometry.Picard
