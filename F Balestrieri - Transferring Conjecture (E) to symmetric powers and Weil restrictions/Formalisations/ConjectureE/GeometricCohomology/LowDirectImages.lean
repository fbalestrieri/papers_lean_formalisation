import ConjectureE.GeometricCohomology.ConstantClasses
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Sites.ConstantSheaf

/-! # The low-degree direct images on the base -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Direct

open Module CategoryTheory CategoryTheory.Limits TopCat TopCat.Presheaf
open TopologicalSpace Opposite

open Cohomology
open Excision
variable {K : Type} [Field K] {X Y Z B U : TopCat.{0}} {n : ℕ}
    {f : X ⟶ B} {x : B}

abbrev coeffs (B : TopCat.{0}) (K : Type) [Field K] :=
  (constantSheaf (Opens.grothendieckTopology B) (ModuleCat K)).obj (ModuleCat.of K K)

end Node.Direct

end
end ConjectureE.GeometricCohomology
