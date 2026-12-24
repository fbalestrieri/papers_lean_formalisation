import Transfer.PushdownApproximation
import Transfer.BrauerStability

/-! # Propositions 3.2 and 4.3 over the original number field

Only finiteness of the Brauer quotient over F is needed here. Lemma 2.4
supplies the auxiliary field before the prescription of the completions.
-/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.Transfer
open ZeroCycle Adelic Brauer Lifting Adelic.Arithmetic GeometricModels
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1050000

variable {F : Type} [Field F] [NumberField F] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of F)) [IsProper p] [Finite (ModuloConstants p)]

/-- Proposition 3.2, with both the effective cycles and the primary
orthogonal adelic point inducing them. The given representatives need
only cover the primary quotient, and N can be any common annihilator. -/
theorem proposition_3_2 (hp : Variety p)
    (P : Finset ℕ) (hP : ∀ l ∈ P, Nat.Prime l)
    (S : Set (Place F)) (hS : S.Finite)
    {d : ℤ} {z : ∀ v, ZeroCycle (localScheme p v)} (hz : OrthogonalCycles p d z)
    (y : ClosedPoint X) (A : Set (Br X)) (hA : A.Finite)
    (cover : ∀ a : ModuloConstants p, Primary P a → ∃ b ∈ A, modConstants p b = a)
    (N : ℕ+) (kill : ∀ b ∈ A, N.val • b = 0) :
    PrescribedAdelicPoints p P S d z y N :=
  proposition_3_2_of_surjectivity p hp P (lemma_2_4_surjective_of_finite p hp P hP)
    S hS hz y A hA cover N kill

/-- Proposition 4.3, in ordinary Chow groups at every place. -/
theorem proposition_4_3 (hp : Variety p)
    (app : PrimaryPointApproximation p) : OrdinaryCycleApproximation p :=
  proposition_4_3_of_surjectivity p hp (lemma_2_4_surjective_of_finite p hp) app

/-- Applying the degree-corrected approximation also in the modified
local groups gives exactness by Proposition 4.4. -/
theorem exact_of_primary_approximation_of_finite (hp : Variety p)
    (app : PrimaryPointApproximation p) : ConjectureEExact p :=
  exact_of_cycle_approximation hp ((ordinary_iff_modified p hp).mp (proposition_4_3 p hp app))

end
end ConjectureE.Transfer
