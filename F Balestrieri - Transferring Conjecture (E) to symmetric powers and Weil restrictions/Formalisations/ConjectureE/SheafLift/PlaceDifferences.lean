import ConjectureE.SheafLift.PlaceOrbits

/-! # Differences on cyclic orbits of places -/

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

theorem difference_table {G : Type} [Group G] [Fintype G] {M : Type} [AddCommGroup M]
    (g : G) (gen : ∀ a, a ∈ Subgroup.zpowers g) (f : G → M) (hf : ∑ a, f a = 0) :
    ∃ r : G → M, (∀ a, r (a*g) - r a = f a) ∧
      ∀ a, ∃ n : ℕ, r a = ∑ j ∈ Finset.range n, f (g^j) := by
  have rep (a : G) : ∃ n : ℕ, n < orderOf g ∧ g^n = a := by
    obtain ⟨j,rfl⟩ := generator_pow gen a
    exact ⟨j % orderOf g,Nat.mod_lt _ (orderOf_pos g),pow_mod_orderOf _ _⟩
  choose k hk ek using rep
  let S (n : ℕ) := ∑ j ∈ Finset.range n, f (g^j)
  have last : S (orderOf g) = 0 := by
    refine Eq.trans ?_ hf
    exact Finset.sum_bij (fun j _ => g^j) (fun j _ => Finset.mem_univ _)
      (fun a ha b hb => pow_injOn_Iio_orderOf (Finset.mem_range.mp ha)
        (Finset.mem_range.mp hb))
      (fun a _ => ⟨k a,Finset.mem_range.mpr (hk a),ek a⟩) (fun _ _ => rfl)
  refine ⟨fun a => S (k a),fun a => ?_,fun a => ⟨k a,rfl⟩⟩
  have h : S (k (a*g)) = S (k a + 1) := by
    have e : g ^ k (a*g) = g ^ (k a + 1) := by rw [pow_succ,ek,ek]
    by_cases H : k a + 1 = orderOf g
    · rw [H,pow_orderOf_eq_one] at e
      have u : k (a*g) = 0 := pow_injOn_Iio_orderOf (x := g)
        (hk (a*g)) (orderOf_pos g) (e.trans (pow_zero g).symm)
      rw [H,last,u]
      simp [S]
    · have hlt : k a + 1 < orderOf g := lt_of_le_of_ne (Nat.succ_le_of_lt (hk a)) H
      exact congrArg S (pow_injOn_Iio_orderOf (hk (a*g)) hlt e)
  dsimp only
  rw [h,show S (k a + 1) = S (k a) + f (g ^ k a) from Finset.sum_range_succ _ _,ek,
    add_sub_cancel_left]

def Permitted (b : Place E → AddCircle (1 : ℚ)) : Prop :=
  (∀ w, w.isReal → (2 : ℕ) • b w = 0) ∧ (∀ w, ¬w.isFin → ¬w.isReal → b w = 0)

theorem solve_places [Fact (Nat.card Gal(E/K)).Prime]
    (g : Gal(E/K)) (gen : ∀ a, a ∈ Subgroup.zpowers g)
    (b : Place E → AddCircle (1 : ℚ)) (hb : Function.HasFiniteSupport b)
    (allow : Permitted b) (fixed : ∀ w, move g w = w → b w = 0)
    (zero : ∀ w, ∑ a : Gal(E/K), b (move a w) = 0) :
    ∃ r : Place E → AddCircle (1 : ℚ), Function.HasFiniteSupport r ∧ Permitted r ∧
      ∀ w, r (move g w) - r w = b w := by
  choose R diff pref using fun w => difference_table g gen (fun a => b (move a w)) (zero w)
  choose u hu using start_reach K (E := E)
  let r (w : Place E) := R (start K w) (u w)
  have terms (w : Place E) :
      ∃ (a : Gal(E/K)) (n : ℕ), r w = ∑ j ∈ Finset.range n, b (move (a*g^j) w) := by
    obtain ⟨n,hn⟩ := pref (start K w) (u w)
    obtain ⟨a,ha⟩ := start_mem K w
    dsimp only at ha
    refine ⟨a,n,hn.trans ?_⟩
    exact Finset.sum_congr rfl fun j _ => by rw [move_mul,ha]
  refine ⟨r,?_,⟨?_,?_⟩,?_⟩
  · have H (a : Gal(E/K)) : Function.HasFiniteSupport (b ∘ move a) :=
      Function.HasFiniteSupport.comp_of_injective (moveEquiv a).injective hb
    apply (Set.finite_iUnion H).subset
    intro w hw
    by_contra e
    obtain ⟨a,n,h⟩ := terms w
    apply hw
    rw [h]
    apply Finset.sum_eq_zero
    intro j _
    exact not_ne_iff.mp fun hx => e (Set.mem_iUnion.mpr ⟨a*g^j,hx⟩)
  · intro w hw
    obtain ⟨a,n,h⟩ := terms w
    rw [h,← Finset.sum_nsmul]
    exact Finset.sum_eq_zero fun j _ => allow.1 _ ((real_move _ _).mpr hw)
  · intro w hf hr
    obtain ⟨a,n,h⟩ := terms w
    rw [h]
    exact Finset.sum_eq_zero fun j _ =>
      allow.2 _ (mt (fin_move _ _).mp hf) (mt (real_move _ _).mp hr)
  intro w
  by_cases hw : move g w = w
  · rw [fixed w hw,hw,sub_self]
  have e : u (move g w) = u w * g := by
    have H := unique_move w hw (u (move g w)*g⁻¹) (u w) (by
      have hh := hu (move g w)
      rw [start_move] at hh
      rw [move_mul,hh,← move_mul,mul_inv_cancel,move_one]) (hu w)
    exact (mul_inv_eq_iff_eq_mul.mp H)
  unfold r
  rw [start_move,e,diff,hu]

end
end ConjectureE.SheafLift.Third
