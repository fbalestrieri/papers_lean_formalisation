import Mathlib.Tactic

/-! # Finite projections with prescribed first derivatives -/

open Polynomial
namespace ConjectureE.Projection
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {s : Set A}

omit [Algebra k A] in
theorem large_substitution [Nontrivial A] {d N : ℕ} (hd : 0 < d) (hn : 0 < N)
    (a : A) (f : ℕ → A[X]) (hf : ∀ i < d, (f i).natDegree < N) :
    let t := X^N + C a
    (t^d + ∑ i ∈ Finset.range d, f i * t^i).Monic := by
  let t := X^N + C a
  have ht : t.Monic := monic_X_pow_add_C a hn.ne'
  have e : t.natDegree = N := natDegree_X_pow_add_C
  apply (ht.pow d).add_of_left
  apply degree_lt_degree
  rw [ht.natDegree_pow,e]
  apply lt_of_le_of_lt (b := d*N-1) _ (by have := Nat.mul_pos hd hn; omega)
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have h := Finset.mem_range.mp hi
  refine natDegree_mul_le.trans ?_
  rw [ht.natDegree_pow,e]
  have h' := Nat.mul_le_mul_right N h
  rw [Nat.succ_mul] at h'
  have := hf i h
  omega

theorem coefficient_in_one (x : A) (a : Algebra.adjoin k (insert x s)) :
    ∃ f : Polynomial (Algebra.adjoin k s), aeval x f = a.val := by
  obtain ⟨a,h⟩ := a
  rw [show insert x s = s ∪ {x} from (Set.union_singleton ..).symm,
    Algebra.adjoin_union_eq_adjoin_adjoin,Algebra.adjoin_singleton_eq_range_aeval] at h
  exact h

theorem integral_after_change [Nontrivial A] (x z : A)
    (hz : IsIntegral (Algebra.adjoin k (insert x s)) z) :
    ∃ N : ℕ, 1 < N ∧ IsIntegral (Algebra.adjoin k (insert (z - x^N) s)) x := by
  obtain ⟨P,hm,he⟩ := hz
  let d := P.natDegree
  have hd : 0 < d := by
    by_contra! h
    have e : P = 1 := hm.natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    rw [e,eval₂_one] at he
    exact one_ne_zero he
  choose q hq using fun i => coefficient_in_one (k := k) (s := s) x (P.coeff i)
  let N := (Finset.range d).sup (fun i => (q i).natDegree) + 2
  have hn : 1 < N := by unfold N; omega
  let B := Algebra.adjoin k (insert (z - x^N) s)
  let u : B := ⟨_,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  let j : Algebra.adjoin k s →ₐ[k] B := Subalgebra.inclusion
    (Algebra.adjoin_mono (Set.subset_insert _ _))
  let f (i : ℕ) := (q i).map j.toRingHom
  have hf (i : ℕ) (hi : i < d) : (f i).natDegree < N := by
    apply lt_of_le_of_lt natDegree_map_le
    exact lt_of_le_of_lt (Finset.le_sup (f := fun i => (q i).natDegree)
      (Finset.mem_range.mpr hi)) (by unfold N; omega)
  let t := X^N + C u
  refine ⟨N,hn,t^d + ∑ i ∈ Finset.range d, f i * t^i,large_substitution hd (by omega) u f hf,?_⟩
  change aeval x _ = (0 : A)
  have et : aeval x t = z := by
    unfold t
    rw [map_add,map_pow,aeval_X,aeval_C]
    change x^N + (z - x^N) = z
    abel
  have ef (i : ℕ) : aeval x (f i) = (P.coeff i).val := by
    unfold f
    rw [aeval_def,eval₂_map]
    exact hq i
  rw [map_add,map_pow,map_sum,et]
  rw [eval₂_eq_sum_range,Finset.sum_range_succ,hm.coeff_natDegree,map_one,one_mul] at he
  refine (add_comm _ _).trans (Eq.trans ?_ he)
  apply congrArg (· + z^d)
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_pow]
  exact congrArg₂ (· * ·) (ef i) (congrArg (· ^ i) et)

/-- All elements remain integral if each old generator is integral
over the new family. -/
theorem integral_replace {t : Set A} (h : ∀ a : A, IsIntegral (Algebra.adjoin k s) a)
    (ht : ∀ x ∈ s, IsIntegral (Algebra.adjoin k t) x) :
    ∀ a : A, IsIntegral (Algebra.adjoin k t) a := by
  let B := Algebra.adjoin k t
  let C := integralClosure B A
  have le : Algebra.adjoin k s ≤ C.restrictScalars k :=
    Algebra.adjoin_le fun a ha => ht a ha
  let j : Algebra.adjoin k s →ₐ[k] C.restrictScalars k := Subalgebra.inclusion le
  intro a
  obtain ⟨p,hp,e⟩ := h a
  haveI : IsScalarTower B C A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine isIntegral_trans (R := B) (A := C) a ?_
  refine ⟨p.map j.toRingHom,hp.map _,?_⟩
  rw [eval₂_map]
  exact e

theorem integral_in {x : A} (hx : x ∈ s) : IsIntegral (Algebra.adjoin k s) x :=
  isIntegral_algebraMap (A := A) (x := (⟨x,Algebra.subset_adjoin hx⟩ : Algebra.adjoin k s))

theorem change_many [Nontrivial A] {ι : Type} (x z : ι → A) (F : Finset ι)
    (h : ∀ a : A, IsIntegral (Algebra.adjoin k (s ∪ x '' (F : Set ι))) a) :
    ∃ N : ι → ℕ, (∀ i, 1 < N i) ∧ ∀ a : A,
      IsIntegral (Algebra.adjoin k (s ∪ (fun i => z i - x i ^ N i) '' (F : Set ι))) a := by
  classical
  induction F using Finset.induction_on generalizing s with
  | empty => exact ⟨fun _ => 2,fun _ => Nat.lt_succ_self 1,by
      rw [Finset.coe_empty,Set.image_empty] at h ⊢
      exact h⟩
  | @insert i F hi ih =>
    rw [Finset.coe_insert,Set.image_insert_eq,Set.union_insert] at h
    obtain ⟨n,hn,hu⟩ := integral_after_change (x i) (z i) (h (z i))
    let a := z i - x i^n
    have H : ∀ b : A, IsIntegral (Algebra.adjoin k (insert a s ∪ x '' (F : Set ι))) b := by
      rw [Set.insert_union]
      apply integral_replace h
      rintro b (rfl|hb)
      · exact hu
      exact integral_in (Set.mem_insert_of_mem _ hb)
    obtain ⟨N,hN,he⟩ := ih H
    refine ⟨Function.update N i n,fun j => ?_,?_⟩
    · by_cases e : j = i
      · rw [e,Function.update_self]; exact hn
      rw [Function.update_of_ne e]; exact hN _
    have eq : (fun j => z j - x j ^ Function.update N i n j) '' (F : Set ι) =
        (fun j => z j - x j ^ N j) '' (F : Set ι) := by
      apply Set.EqOn.image_eq
      intro j hj
      have ne : j ≠ i := fun e => hi (e ▸ hj)
      simp only [Function.update_of_ne ne]
    rw [Finset.coe_insert,Set.image_insert_eq,eq,Function.update_self,
      Set.union_insert,← Set.insert_union]
    exact he

end
end ConjectureE.Projection
