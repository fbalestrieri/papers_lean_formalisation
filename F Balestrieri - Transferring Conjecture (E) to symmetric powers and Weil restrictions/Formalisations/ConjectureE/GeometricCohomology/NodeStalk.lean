import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

/-! # Stalkwise specialization at a node -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node

open Module CategoryTheory TopCat TopCat.Presheaf

variable {K V H W : Type} [Field K]
    [AddCommGroup V] [Module K V]
    [AddCommGroup H] [Module K H]
    [AddCommGroup W] [Module K W]

variable {X Y : TopCat.{0}} {F G : X.Sheaf (ModuleCat.{0} K)} {x : X}

abbrev stalkMap (a : F ⟶ G) (x : X) :=
  (stalkFunctor (ModuleCat K) x).map a.hom

end Node

end
end ConjectureE.GeometricCohomology
