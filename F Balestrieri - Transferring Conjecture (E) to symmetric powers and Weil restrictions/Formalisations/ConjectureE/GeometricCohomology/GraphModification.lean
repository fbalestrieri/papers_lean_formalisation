import ConjectureE.GeometricCohomology.ProjectiveClosure

/-! # The underlying space of a scheme of finite type over a field is Noetherian -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y S T V : Scheme.{0}} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]

open Hypersurface ProjectiveSpace ProjectiveSpace.Equations ConjectureEGeometry.AuxiliaryProduct
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {n d : ℕ}
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open ConnectedSections SmoothDimension Monic.Parameters
variable {m : ℕ} {ι : Type} {M : Set X} {p : X ⟶ Spec (.of k)}
    {j : X ⟶ Proj (projGrading k n)}

variable {D D' Z Z' : Scheme.{0}} {r : ℕ} {a : D ⟶ X}
    {F : Fin r → MvPolynomial (Fin (n+1)) k}
    {P : Fin r → MvPolynomial (Fin (n+1)) (MvPolynomial ι k)}
    {t : ι → k} {u : Z ⟶ family (Fin r) p} {v : Z' ⟶ Z}

variable {i : D ⟶ X} {Q : Fin (r+1) → MvPolynomial (Fin (n+1)) k}

open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ZeroCycles
namespace ProjectiveGraph
variable {A : ProjectiveGraph j p Q} [IsClosedImmersion i]

open TopologicalSpace

variable [GeometricallyIntegral (i ≫ p)] [Smooth (i ≫ p)]

variable [IsAlgClosed k]

omit [IsAlgClosed k] in
theorem finite_type_noetherian (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] :
    NoetherianSpace X := by
  haveI : IsNoetherian X :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian p
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace p }
  exact IsNoetherian.noetherianSpace

end ProjectiveGraph

end
end ConjectureE.GeometricCohomology
