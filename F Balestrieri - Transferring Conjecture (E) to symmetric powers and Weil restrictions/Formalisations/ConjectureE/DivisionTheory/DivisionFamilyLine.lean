import ConjectureE.ComparisonTheory.TraceKummer

/-! # Integrality of a flat family with geometrically integral fibres over an integral base -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.DivisionTheory.Division
open Hypersurface Infinitesimal ProjectiveSpace SheafLift
open ConjectureEGeometry.AuxiliaryProduct ConjectureEGeometry.AffineCover
open PrincipalOrders ChowFiniteOrder Pic.Frame Divisor
open scoped Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500

variable {X Y S T V W L B D Z U : Scheme.{0}} {R A : Type} [CommRing R] [CommRing A]
    {k E F : Type} [Field k] [Field E] [Field F] {m n r : ℕ}
local notation "pt" K:arg => Spec (CommRingCat.of K)

open IsLocalRing
variable {j : S ⟶ X} {d : Pic.H X}

open SmoothDimension

theorem integral_source (f : X ⟶ S) [IsIntegral S] [Flat f] [GeometricallyIntegral f] :
    IsIntegral X := by
  let e := IsPullback.of_hasPullback f (genericMorphism S)
  haveI : IsIntegral (pullback f (genericMorphism S)) :=
    GeometricallyIntegral.geometrically_isIntegral (f := f) (genericMorphism S) _ _ e
  haveI := CurveMap.generic_dominant S
  exact CurveMap.integral_of_flat_pullback e.flip

end
end ConjectureE.DivisionTheory.Division
