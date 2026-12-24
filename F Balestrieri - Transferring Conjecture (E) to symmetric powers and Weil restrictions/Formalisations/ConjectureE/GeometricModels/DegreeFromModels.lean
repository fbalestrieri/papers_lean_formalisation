import ConjectureE.Ultra.ResidueFamilies
import ConjectureE.GeometricModels.SymmetricDegree

/-! # Residue agreement for geometrically simply connected varieties in characteristic zero -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter NumberField
open ConjectureEGeometry.ProjectiveQuotient
namespace ConjectureE.GeometricModels
open ZeroCycle Adelic Ultra Infinitesimal SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 115000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] [NumberField k] {X V : Scheme.{0}}
    {p : X ⟶ space k} {s : V ⟶ space k} [IsProper p] [IsProper s]
omit [NumberField k] in
theorem simply_connected_residues [CharZero k] : SimplyConnectedResidues k := by
  intro Y q _ h hs l hl
  haveI := h.smooth
  haveI := h.geometricallyIntegral
  exact Ultra.simply_connected_residue q l hl.pos hs

end
end ConjectureE.GeometricModels
