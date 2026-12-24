import ConjectureE.GeometricCohomology.CupDifferential

/-! # Support and transgression of cup products -/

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

def one (X : TopCat.{0}) (K : Type) [Field K] : SC X K 0 := assign (Sing X) (fun _ => 1)

theorem one_val (σ : (Sing X) _⦋0⦌) : val (one X K) σ = 1 :=
  assign_simplex _ _ _

theorem one_closed (X : TopCat.{0}) (K : Type) [Field K] : deriv (one X K) = 0 := by
  apply simplex_ext (P := Sing X)
  intro σ
  refine (val_deriv _ σ).trans ?_
  simp [Fin.sum_univ_two,one_val]

theorem cut_one (i : Y ⟶ X) (K : Type) [Field K] :
    cut i K 0 (one X K) = one Y K := by
  apply simplex_ext (P := Sing Y)
  intro σ
  exact (cut_apply _ _ _).trans ((one_val _).trans (one_val _).symm)

end Node.Cup

end
end ConjectureE.GeometricCohomology
