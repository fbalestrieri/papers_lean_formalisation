import ConjectureE.Core.SplittingModel

/-! # Geometric integrality of the identity morphism

The base change of the identity along any field-valued point is an
isomorphism, so its source is integral.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.EtaleBrauer
namespace ConjectureE
open ZeroCycle Brauer Adelic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {Y V W : Scheme.{0}} (s : Y ⟶ Spec (.of k))

local instance : ObjectProperty.IsClosedUnderIsomorphisms (C := Scheme.{0}) IsIntegral :=
  ⟨fun e h => @IsIntegral.of_isIso _ _ h e.hom _⟩

theorem geometric_integral_id (Y : Scheme.{0}) : GeometricallyIntegral (𝟙 Y) := by
  constructor
  apply (geometrically_iff_of_isClosedUnderIsomorphisms (P := IsIntegral)).mpr
  intro F _ t
  exact IsIntegral.of_isIso (inv (pullback.snd (𝟙 Y) t))

end
end ConjectureE
