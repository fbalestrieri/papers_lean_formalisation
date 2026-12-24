import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.Tactic

/-! # A nonzero simultaneous solution of fewer equations than variables -/

open MvPolynomial
namespace ConjectureE.Tsen
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {ι J k : Type} [Field k]

/-- Setting more coordinates to zero gives a strictly larger prime. -/
theorem coordinate_height (k : Type) [Field k] (s : Finset ι) (I : Ideal (MvPolynomial ι k))
    [I.IsPrime] (h : ∀ i ∈ s, X i ∈ I) : (s.card : ℕ∞) ≤ I.height := by
  classical
  let f (t : Finset ι) := eval₂Hom (C : k →+* MvPolynomial ι k) (fun i => if i ∈ t then 0 else X i)
  have he (t : Finset ι) (p : MvPolynomial ι k) :
      p - f t p ∈ Ideal.span (X '' (t : Set ι)) := by
    let J := Ideal.span (X '' (t : Set ι) : Set (MvPolynomial ι k))
    have hj : (Ideal.Quotient.mk J).comp (f t) = Ideal.Quotient.mk J := by
      refine MvPolynomial.ringHom_ext (by simp [f]) (fun i => ?_)
      by_cases hi : i ∈ t
      · simp only [f,RingHom.comp_apply,eval₂Hom_X',if_pos hi,map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span
          (Set.mem_image_of_mem X hi))).symm
      simp [f,hi]
    exact Ideal.Quotient.eq.mp (DFunLike.congr_fun hj p).symm
  have sub (t : Finset ι) (P : Ideal (MvPolynomial ι k)) (ht : ∀ i ∈ t, X i ∈ P) :
      RingHom.ker (f t) ≤ P := by
    intro p hp
    have e := he t p
    rw [RingHom.mem_ker] at hp
    rw [hp,sub_zero] at e
    exact (Ideal.span_le.mpr (Set.image_subset_iff.mpr (fun i hi => ht i hi))) e
  haveI prime (t : Finset ι) : (RingHom.ker (f t)).IsPrime := RingHom.ker_isPrime _
  have aux (t : Finset ι) : (t.card : ℕ∞) ≤ (RingHom.ker (f t)).height := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have lt : RingHom.ker (f t) < RingHom.ker (f (insert a t)) := by
        refine lt_iff_le_not_ge.mpr ⟨sub t _ (by
          intro i hi
          simp [RingHom.mem_ker,f,hi]),?_⟩
        intro ge
        have hx := ge (show X a ∈ RingHom.ker (f (insert a t)) by simp [RingHom.mem_ker,f])
        simp [RingHom.mem_ker,f,ha,X_ne_zero] at hx
      rw [Finset.card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
      exact (add_le_add_left ih 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime lt)
  exact (aux s).trans (Ideal.height_mono (sub s I h))

/-- The equations need only vanish at the origin. -/
theorem simultaneous [IsAlgClosed k] [Fintype ι] [Fintype J]
    (P : J → MvPolynomial ι k) (h0 : ∀ j, eval 0 (P j) = 0)
    (lt : Fintype.card J < Fintype.card ι) :
    ∃ x : ι → k, x ≠ 0 ∧ ∀ j, eval x (P j) = 0 := by
  classical
  by_contra! h
  let s := Finset.univ.image P
  let I := Ideal.span (s : Set (MvPolynomial ι k))
  let p := RingHom.ker (eval (0 : ι → k))
  haveI : p.IsPrime := RingHom.ker_isPrime _
  have hi : I ≤ p := by
    apply Ideal.span_le.mpr
    intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    exact h0 j
  have hl : zeroLocus k I ⊆ {(0 : ι → k)} := by
    intro x hx
    by_contra hn
    obtain ⟨j,hj⟩ := h x hn
    exact hj ((mem_zeroLocus_iff.mp hx) (P j) (Ideal.subset_span (Finset.mem_image_of_mem _
      (Finset.mem_univ _))))
  have hm : p ∈ I.minimalPrimes := by
    refine ⟨⟨inferInstance,hi⟩,fun q hq _ => ?_⟩
    haveI : q.IsPrime := hq.1
    apply le_trans _ ((Ideal.radical_mono hq.2).trans_eq hq.1.radical)
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    exact le_trans (fun a ha => (mem_vanishingIdeal_singleton_iff _ _).mpr ha)
      (vanishingIdeal_anti_mono hl)
  have hc := coordinate_height k (Finset.univ : Finset ι) p
    (by intro i _; exact eval_X (f := (0 : ι → k)) i)
  have hu : (Fintype.card ι : ℕ∞) ≤ (Fintype.card J : ℕ∞) :=
    hc.trans ((Ideal.height_le_card_of_mem_minimalPrimes_span_finset hm).trans
      (Nat.cast_le.mpr Finset.card_image_le))
  exact lt.not_ge (Nat.cast_le.mp hu)

end
end ConjectureE.Tsen
