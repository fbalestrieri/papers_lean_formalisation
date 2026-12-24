import ConjectureE.SheafLift.RealInvariant
import ConjectureE.SheafLift.CyclicSections

/-! # Choosing a starting point on each orbit -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Third
open Infinitesimal
noncomputable section

set_option synthInstance.maxHeartbeats 35000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

attribute [local instance high] FinitePlaces.nontriviallyNormed
variable {K E : Type} [Field K] [Field E] [NumberField E]

open NumberField IsDedekindDomain FieldCohomology
open FinitePlaces renaming Completion → CompAt

open Adelic Adelic.Arithmetic
variable [Algebra K E]

open scoped Classical

def moveEquiv (g : Gal(E/K)) : Place E ≃ Place E where
  toFun := move g
  invFun := move g⁻¹
  left_inv w := by rw [← move_mul,mul_inv_cancel,move_one]
  right_inv w := by rw [← move_mul,inv_mul_cancel,move_one]

theorem real_move (g : Gal(E/K)) (w : Place E) : (move g w).isReal ↔ w.isReal := by
  cases w <;> rfl

theorem fin_move (g : Gal(E/K)) (w : Place E) : (move g w).isFin ↔ w.isFin := by
  cases w <;> rfl

variable (K) in
def placesOf (w : Place E) : Set (Place E) := Set.range fun g : Gal(E/K) => move g w

variable (K) in
def start (w : Place E) : Place E :=
  Classical.choose (show (placesOf K w).Nonempty from ⟨w,1,move_one w⟩)

variable (K) in
theorem start_mem (w : Place E) : start K w ∈ placesOf K w :=
  Classical.choose_spec (show (placesOf K w).Nonempty from ⟨w,1,move_one w⟩)

theorem start_move (g : Gal(E/K)) (w : Place E) : start K (move g w) = start K w := by
  have H : placesOf K (move g w) = placesOf K w := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨g*a,move_mul g a w⟩
    · rintro ⟨a,rfl⟩
      exact ⟨g⁻¹*a,by dsimp only; rw [← move_mul,mul_inv_cancel_left]⟩
  have eq : ∀ (S T : Set (Place E)) (hs : S.Nonempty) (ht : T.Nonempty), S = T →
      Classical.choose hs = Classical.choose ht := by
    rintro S _ hs ht rfl
    rfl
  exact eq _ _ _ _ H

variable (K) in
theorem start_reach (w : Place E) : ∃ g : Gal(E/K), move g (start K w) = w := by
  obtain ⟨a,ha⟩ := start_mem K w
  exact ⟨a⁻¹,by rw [← ha,← move_mul,mul_inv_cancel,move_one]⟩

variable [Fintype Gal(E/K)]

theorem fixed_of_prime [Fact (Nat.card Gal(E/K)).Prime] (w : Place E)
    {g : Gal(E/K)} (hg : g ≠ 1) (h : move g w = w) (a : Gal(E/K)) :
    move a w = w := by
  obtain ⟨j,rfl⟩ := generator_pow (fun _ => mem_zpowers_of_prime_card rfl hg) a
  induction j with
  | zero => rw [pow_zero,move_one]
  | succ j ih => rw [pow_succ,move_mul,ih,h]

theorem unique_move [Fact (Nat.card Gal(E/K)).Prime]
    (w : Place E) {g : Gal(E/K)} (hg : move g w ≠ w)
    (a b : Gal(E/K)) (ha : move a (start K w) = w)
    (hb : move b (start K w) = w) : a = b := by
  by_contra hne
  apply hg
  apply fixed_of_prime w (g := a⁻¹*b) (by rwa [Ne,inv_mul_eq_one])
  rw [← ha,← move_mul,mul_inv_cancel_left,hb,ha]

end
end ConjectureE.SheafLift.Third
