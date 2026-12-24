import ConjectureE.GeometricCohomology.CochainProduct

/-! # The Alexander–Whitney differential formula in singular cochains -/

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

theorem val_deriv (u : SC X K p) (σ : (Sing X) _⦋p+1⦌) :
    val (deriv u) σ = ∑ i : Fin (p+2), (-1 : K)^i.val * val u ((Sing X).δ i σ) := by
  refine (d_simplex _ u σ).trans ?_
  simp only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,val]
  rfl

end Node.Cup

end
end ConjectureE.GeometricCohomology
