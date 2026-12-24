import ConjectureE.GeometricCohomology.Jets.SmoothCoordinates

/-! # Removing the singular locus of a reduced irreducible discriminant -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open MvPolynomial
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] {A B R : Type}
  [CommRing A] [CommRing B] [CommRing R] {ι : Type} {n m d r : ℕ}

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ProjectiveSpace
open ConjectureEGeometry.AuxiliaryProduct
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec (.of k)}
    {j : X ⟶ Proj (projGrading k n)} {i l : Fin (n+1)}
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open TopologicalSpace Topology Hypersurface

abbrev reducedIdeal {Z : Set X} (hc : IsClosed Z) :=
  Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨Z,hc⟩

end
end ConjectureE.GeometricCohomology.Jet
