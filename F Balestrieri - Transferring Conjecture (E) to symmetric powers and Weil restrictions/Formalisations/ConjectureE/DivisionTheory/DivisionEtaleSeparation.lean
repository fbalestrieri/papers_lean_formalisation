import ConjectureE.DivisionTheory.DivisionClosureAction

/-! # Separating simultaneous residue evaluations by integer linear combinations -/

namespace ConjectureE.DivisionTheory.Division
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

open scoped nonZeroDivisors TensorProduct
open IsLocalRing
variable {k K L : Type} [Field k] [Field K] [Field L]
    {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

variable {G : Type} [IsDomain S] [CharZero S]
variable {M : Type} [AddCommGroup M]

theorem finite_affine_zero {u v : S} (h : u ≠ 0 ∨ v ≠ 0) :
    {n : ℕ | u + n • v = 0}.Finite := by
  apply Set.Subsingleton.finite
  intro m hm n hn
  change u + m • v = 0 at hm
  change u + n • v = 0 at hn
  have hv : v ≠ 0 := by
    rintro rfl
    rw [smul_zero,add_zero] at hm
    exact h.elim (fun h => h hm) (fun h => h rfl)
  rw [nsmul_eq_mul] at hm hn
  exact Nat.cast_injective (mul_right_cancel₀ hv (add_left_cancel (hm.trans hn.symm)))

/-- Both the proposed element and its translate can avoid every one
of finitely many proper kernels. -/
theorem avoid_pair (s : Finset G) (f : G → M →+ S) (b : M)
    (h : ∀ i ∈ s, ∃ x, f i x ≠ 0) :
    ∃ z, ∀ i ∈ s, f i z ≠ 0 ∧ f i (z+b) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,fun _ hi => (Finset.notMem_empty _ hi).elim⟩
  | @insert j s hj ih =>
    obtain ⟨x,hx⟩ := h j (Finset.mem_insert_self ..)
    obtain ⟨z,hz⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    let bad (i : G) := {n : ℕ | f i z + n • f i x = 0} ∪ {n : ℕ | f i (z+b) + n • f i x = 0}
    have hf : ∀ i ∈ insert j s, (bad i).Finite := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (finite_affine_zero (Or.inr hx)).union (finite_affine_zero (Or.inr hx))
      exact (finite_affine_zero (Or.inl (hz i hi).1)).union
        (finite_affine_zero (Or.inl (hz i hi).2))
    obtain ⟨n,hn⟩ := ((insert j s : Finset G).finite_toSet.biUnion (t := bad) hf).exists_notMem
    refine ⟨z+n • x,fun i hi => ?_⟩
    have hg : n ∉ bad i := fun e => hn (Set.mem_biUnion hi e)
    rw [add_right_comm z, map_add, map_nsmul,map_add (f i) (z+b), map_nsmul]
    exact ⟨fun h => hg (Or.inl h),fun h => hg (Or.inr h)⟩

end
end ConjectureE.DivisionTheory.Division
