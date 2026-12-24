import ConjectureE.CurveMap.DiagonalAgreement

/-! # Residue agreement for geometrically simply connected varieties -/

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

/-- Require residue agreement at each prime for every geometrically
simply connected variety over the ground field. -/
def SimplyConnectedResidues (k : Type) [Field k] : Prop :=
  ∀ (V : Scheme.{0}) (s : V ⟶ space k) [IsProper s], Variety s →
    GeometricallySimplyConnected s → ∀ l, Nat.Prime l → ResidueAgreement s l

end
end ConjectureE.GeometricModels
