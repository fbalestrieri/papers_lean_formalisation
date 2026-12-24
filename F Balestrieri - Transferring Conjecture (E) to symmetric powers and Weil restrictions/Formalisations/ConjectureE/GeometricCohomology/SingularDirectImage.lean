import ConjectureE.GeometricCohomology.PuncturedGenerator

/-! # The presheaf of singular cohomology on inverse images of opens -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Direct

open Module CategoryTheory CategoryTheory.Limits TopCat
open TopologicalSpace Opposite

open Cohomology
open Excision
variable {K : Type} [Field K] {X Y Z B U : TopCat.{0}} {n : ℕ}
    {f : X ⟶ B} {x : B}

/-- The subspace over a set of parameters, and the individual fibre. -/
abbrev over (f : X ⟶ B) (S : Set B) := space (f ⁻¹' S)
abbrev fibre (f : X ⟶ B) (x : B) := over f {x}

def embed (f : X ⟶ B) {S T : Set B} (h : S ⊆ T) : over f S ⟶ over f T :=
  incl (Set.preimage_mono h)

abbrev atPoint (f : X ⟶ B) {S : Set B} {x : B} (h : x ∈ S) :
    fibre f x ⟶ over f S :=
  embed f (Set.singleton_subset_iff.mpr h)

end Node.Direct

end
end ConjectureE.GeometricCohomology
