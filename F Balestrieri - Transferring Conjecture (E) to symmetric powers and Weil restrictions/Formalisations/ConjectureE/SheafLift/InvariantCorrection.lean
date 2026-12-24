import ConjectureE.SheafLift.PlaceDifferences
import ConjectureE.SheafLift.AdicRestriction

/-! # Adjusting the invariant sum at finite places -/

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

variable [Fintype Gal(E/K)]

/-- Averaging a point mass after dividing its value works even when
the orbit has a nontrivial stabilizer. -/
theorem sum_correction (g : Gal(E/K)) (t : AddCircle (1 : ℚ)) :
    ∃ c : Place E → AddCircle (1 : ℚ), Function.HasFiniteSupport c ∧
      (∀ w, ¬w.isFin → c w = 0) ∧ (∀ w, c (move g w) = c w) ∧ ∑ᶠ w, c w = t := by
  obtain ⟨v⟩ := Place.finite_nonempty (K := E)
  obtain ⟨a,ha⟩ := circle_div (Fintype.card_pos (α := Gal(E/K))).ne' t
  let f (w : Place E) := if w = .finite v then a else 0
  have hf : Function.HasFiniteSupport f := by
    refine (Set.finite_singleton (.finite v : Place E)).subset ?_
    intro w h
    exact of_not_not fun hn => h (if_neg hn)
  have sup (i : Gal(E/K)) : Function.HasFiniteSupport (fun w => f (move i w)) :=
    Function.HasFiniteSupport.comp_of_injective (moveEquiv i).injective hf
  refine ⟨fun w => ∑ i : Gal(E/K), f (move i w),
    Function.HasFiniteSupport.sum sup Finset.univ,?_,?_,?_⟩
  · intro w hw
    refine Finset.sum_eq_zero fun i _ => if_neg ?_
    intro e
    apply hw
    rw [← fin_move i,e]
    trivial
  · intro w
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun i =>
      congrArg f (move_mul g i w).symm
  have hsum (i : Gal(E/K)) : ∑ᶠ w, f (move i w) = a := by
    refine (finsum_comp_equiv (moveEquiv i) (f := f)).trans ?_
    rw [finsum_eq_single f (.finite v) (fun _ hn => if_neg hn)]
    simp [f]
  rw [finsum_sum_comm _ (fun w i => f (move i w)) (fun i _ => sup i)]
  simp only [hsum,Finset.sum_const,Finset.card_univ,ha]

theorem difference_sum_zero [Fact (Nat.card Gal(E/K)).Prime]
    (g : Gal(E/K)) (gen : ∀ a, a ∈ Subgroup.zpowers g)
    (b : Place E → AddCircle (1 : ℚ)) (hb : Function.HasFiniteSupport b)
    (allow : Permitted b) (fixed : ∀ w, move g w = w → b w = 0)
    (zero : ∀ w, ∑ a : Gal(E/K), b (move a w) = 0) :
    ∃ r : Place E → AddCircle (1 : ℚ), Function.HasFiniteSupport r ∧ Permitted r ∧
      (∑ᶠ w, r w) = 0 ∧ ∀ w, r (move g w) - r w = b w := by
  obtain ⟨r,hr,⟨real,complex⟩,diff⟩ := solve_places g gen b hb allow fixed zero
  obtain ⟨c,hc,fin,inv,tot⟩ := sum_correction g (∑ᶠ w, r w)
  refine ⟨fun w => r w - c w,hr.sub hc,⟨?_,?_⟩,?_,?_⟩
  · intro w hw
    dsimp only
    rw [fin w (by cases w <;> simp_all only [Place.isFin,Place.isReal,not_false_eq_true]),sub_zero,real w hw]
  · intro w hf hw
    dsimp only
    rw [fin w hf,sub_zero,complex w hf hw]
  · rw [finsum_sub_distrib hr hc,tot,sub_self]
  intro w
  dsimp only
  rw [inv,sub_sub_sub_cancel_right,diff]

end
end ConjectureE.SheafLift.Third
