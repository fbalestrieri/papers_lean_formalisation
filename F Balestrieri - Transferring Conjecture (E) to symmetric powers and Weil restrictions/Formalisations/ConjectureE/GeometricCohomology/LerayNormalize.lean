import ConjectureE.GeometricCohomology.SectionCoboundary

/-! # Normalization by a section of the family -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Leray

open Module CategoryTheory CategoryTheory.Limits TopCat TopCat.Presheaf
open TopologicalSpace Opposite

variable {K : Type} [Field K] {X : TopCat.{0}}
    {F G H : X.Sheaf (ModuleCat.{0} K)} {x : X} {V W : Opens X}

open Cohomology Excision SingularSheaf
open scoped Simplicial
open Subdivision (SC deriv)
variable {n : ℕ} {Y B : TopCat.{0}}

open Filter Topology

variable {f : X ⟶ B} {s : B ⟶ X} {U T : Opens B} {y : B}

abbrev atOpen {F G : B.Sheaf (ModuleCat.{0} K)} (l : F ⟶ G) (U : Opens B) :=
  (l.hom.app (op U)).hom

theorem natural {F G : B.Sheaf (ModuleCat.{0} K)} (l : F ⟶ G) (i : T ≤ U)
    (u : Extension.sections F U) :
    Extension.res G i (atOpen l U u) = atOpen l T (Extension.res F i u) :=
  congrArg (fun m => m u) (l.hom.naturality (homOfLE i).op).symm

end Node.Leray

end
end ConjectureE.GeometricCohomology
