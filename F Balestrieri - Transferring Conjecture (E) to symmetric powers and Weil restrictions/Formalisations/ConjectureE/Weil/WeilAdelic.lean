import ConjectureE.Weil.WeilPoints
import ConjectureE.ArchPlaces.ArchTensor

/-! # Compatibility of scalar actions over ℚ -/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry ZeroCycles
namespace ConjectureE.Weil
open Adelic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {K : Type} [Field K] [NumberField K] {R X : Scheme.{0}} (p : R ⟶ Spec (.of ℚ)) (q : X ⟶ Spec (.of K)) (ε : scalarExtension K p ⟶ X) (hε : ε ≫ q = extensionStructure K p) (t : Points q)

theorem rationalScalars {F B : Type} [Field F] [Field B] [Algebra ℚ F] [Algebra ℚ B]
    [Algebra F B] : IsScalarTower ℚ F B :=
  IsScalarTower.of_algebraMap_eq fun x => DFunLike.congr_fun
    (Subsingleton.elim (algebraMap ℚ B) ((algebraMap F B).comp (algebraMap ℚ F))) x

end
end ConjectureE.Weil
