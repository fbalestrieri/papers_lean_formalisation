import Mathlib.AlgebraicGeometry.Normalization

/-! # The generic point morphism of an integral scheme

The canonical morphism from the spectrum of the function field is
quasi-compact.
-/
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace ConjectureEGeometry.ChowFiniteOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable (X : Scheme.{u}) [IsIntegral X]

abbrev genericMorphism : Spec X.functionField ⟶ X := X.fromSpecStalk (genericPoint X)

instance genericMorphism_qc : QuasiCompact (genericMorphism X) := by
  letI : IsNoetherianRing X.functionField := inferInstanceAs (IsNoetherianRing (X.presheaf.stalk (genericPoint X)))
  letI : NoetherianSpace (Spec X.functionField) := inferInstance
  infer_instance

end
end ConjectureEGeometry.ChowFiniteOrder
