import ConjectureE.GeometricCohomology.Restriction.FieldDuality

/-! # Alexander–Whitney cochains and their restrictions -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

namespace Node.Cup

open CategoryTheory AlgebraicTopology
open Cohomology Excision Subdivision
open Lefschetz Lefschetz.Support
open scoped Simplicial
open Opposite
variable {X Y Z : TopCat.{0}} {i : Y ⟶ X} {n : ℕ} {K : Type} [Field K]
    {A B C : Set X} {P Q : Set Y}

variable {m p q : ℕ} {S : SSet.{0}}

abbrev val (u : SC X K n) (σ : (Sing X) _⦋n⦌) : K := u (simplex (Sing X) σ)

end Node.Cup

end
end ConjectureE.GeometricCohomology
