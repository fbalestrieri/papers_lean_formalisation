import Transfer.PicardGeometric
import Transfer.LocalDegree

/-! # Lemma 2.1 and Proposition 4.4 over the original number field

We use a cyclic torsor argument to prove the Picard assertion over the
base field. The model and completion arguments can then use exactly the
finiteness hypotheses in the two statements.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.ProjectiveQuotient
open ConjectureEGeometry.KummerSequence
namespace ConjectureE.Transfer
open ZeroCycle Adelic GeometricModels Ultra Symmetric Infinitesimal SheafLift
open Brauer Lifting Adelic.Arithmetic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 115000
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
    {p : X ⟶ space k} [IsProper p]

/-- Br₁(X)/Br₀(X) realised as the image of the geometric restriction
kernel in the quotient by constant classes. -/
abbrev AlgebraicModuloConstants (p : X ⟶ space k) :=
  CyclicDetection.algebraicModulo p

/-- Lemma 2.1(i). The geometric Picard group is torsion-free. -/
theorem lemma_2_1_i (hp : Variety p) (fin : Finite (AlgebraicModuloConstants p)) :
    ∀ n : ℕ, 0 < n → ∀ x : Pic.H (geometricSpace p), n • x = 0 → x = 0 := by
  haveI := hp.smooth
  haveI := hp.geometricallyIntegral
  intro n hn b hb
  induction n using Nat.recOnMul generalizing b with
  | zero => omega
  | one => simpa using hb
  | prime l hl =>
    haveI := power_epi (geometricStructure p) hl.pos
    obtain ⟨c,rfl⟩ := (kummer_image_iff _ l 1 b).mpr hb
    rw [(CyclicDetection.prime_first fin hl).elim c 0,map_zero]
  | mul a d ha hd =>
    rw [mul_smul] at hb
    exact hd (Nat.pos_of_mul_pos_left hn) b (ha (Nat.pos_of_mul_pos_right hn) _ hb)

/-- Lemma 2.1. In (ii) every place outside S is finite, and every finite
place above n is in S. -/
theorem lemma_2_1 (hp : Variety p) (fin : Finite (AlgebraicModuloConstants p)) :
    (∀ n : ℕ, 0 < n → ∀ x : Pic.H (geometricSpace p), n • x = 0 → x = 0) ∧
    ∀ n : ℕ, 0 < n → ∃ S : Set (Place k), S.Finite ∧
      (∀ w : FinitePlace k, (n : 𝓞 k) ∈ w.maximalIdeal.asIdeal → Place.finite w ∈ S) ∧
      ∀ v ∉ S, ∃ hv : v.isFin, Function.Bijective (reduceMap (dvd_refl n) (deg p v hv)) :=
  ⟨lemma_2_1_i hp fin,lemma_2_1_ii_of_picard hp (lemma_2_1_i hp fin)⟩

/-- The weaker consequence of full Brauer finiteness needed in Lemma 2.4. -/
theorem picard_of_finite [Finite (ModuloConstants p)] (hp : Variety p) :
    ∀ n : ℕ, 0 < n → ∀ x : Pic.H (geometricSpace p), n • x = 0 → x = 0 :=
  lemma_2_1_i hp (CyclicDetection.algebraic_of_finite p)

/-- The finite approximation condition implies exactness. -/
theorem exact_of_cycle_approximation [Finite (ModuloConstants p)] (hp : Variety p)
    (app : CycleApproximation p) : ConjectureEExact p :=
  proposition_4_4_of_picard hp (picard_of_finite hp) app

/-- Proposition 4.4. A single completed global class supplies every local
component of a Brauer-orthogonal completed family. -/
theorem proposition_4_4 [Finite (ModuloConstants p)] (hp : Variety p)
    (app : CycleApproximation p) :
    ∀ u : ∀ v, ModCompletion (Local p v), completedBrauerManin p u = 0 →
      ∃ a : ModCompletion (CH0 p), diagonal p a = u :=
  (exact_iff_lifting p).mp (exact_of_cycle_approximation hp app)

end
end ConjectureE.Transfer
