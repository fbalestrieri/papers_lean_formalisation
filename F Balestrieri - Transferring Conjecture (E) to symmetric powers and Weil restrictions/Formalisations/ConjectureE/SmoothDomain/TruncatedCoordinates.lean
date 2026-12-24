import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Smooth.Basic

/-! # Smooth local rings at rational points are domains

Use a polynomial algebra on the elements of the maximal ideal. Formal
smoothness lifts to its finite order neighbourhoods of the origin.
Vanishing of a product at order m+n then forces one factor to vanish
at order m or the other at order n. Krull intersection concludes.
-/

open Algebra IsLocalRing MvPolynomial
namespace ConjectureE.SmoothDomain
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {σ k : Type} [Field k]

theorem vanishing_order (p : MvPolynomial σ k) (n : ℕ) :
    p ∈ idealOfVars σ k ^ n ↔ n ≤ (p : MvPowerSeries σ k).order := by
  rw [mem_pow_idealOfVars_iff']
  constructor
  · intro h
    apply MvPowerSeries.nat_le_order
    intro d hd
    rw [coeff_coe]
    exact h d hd
  · intro h d hd
    rw [← coeff_coe]
    exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hd) h)

theorem product_order {p q : MvPolynomial σ k} {m n : ℕ}
    (h : p * q ∈ idealOfVars σ k ^ (m+n)) :
    p ∈ idealOfVars σ k ^ m ∨ q ∈ idealOfVars σ k ^ n := by
  simp only [vanishing_order, coe_mul, MvPowerSeries.order_mul, Nat.cast_add] at h ⊢
  by_contra! h'
  exact h.not_gt (ENat.add_lt_add h'.1 h'.2)

variable (k) (A : Type) [CommRing A] [IsLocalRing A] [Algebra k A]

abbrev coordinates :=
  aeval (fun x : maximalIdeal A => x.val) (R := k)

theorem coordinates_surjective (h : Function.Surjective (algebraMap k (ResidueField A))) :
    Function.Surjective (coordinates k A) := by
  intro b
  obtain ⟨c,hc⟩ := h (residue A b)
  have he : b - algebraMap k A c ∈ maximalIdeal A := by
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact hc.symm
  refine ⟨C c + X ⟨_,he⟩, ?_⟩
  simp [coordinates]

theorem coordinates_comap :
    Ideal.comap (coordinates k A) (maximalIdeal A) = idealOfVars (maximalIdeal A) k := by
  have le : idealOfVars (maximalIdeal A) k ≤ Ideal.comap (coordinates k A) (maximalIdeal A) := by
    rw [idealOfVars,Ideal.span_le]
    rintro _ ⟨x,rfl⟩
    simp [coordinates]
  refine le_antisymm ?_ le
  intro p hp
  have low : p - C (coeff 0 p) ∈ idealOfVars (maximalIdeal A) k := by
    rw [← pow_one (idealOfVars _ _), mem_pow_idealOfVars_iff']
    intro d hd
    have := (Finsupp.degree_eq_zero_iff d).mp (Nat.lt_one_iff.mp hd)
    subst d
    simp
  have c := sub_mem hp (le low)
  rw [sub_sub_cancel, Ideal.mem_comap, coordinates, aeval_C, ← residue_eq_zero_iff] at c
  have hz : coeff 0 p = 0 :=
    (algebraMap k (ResidueField A)).injective (c.trans (map_zero _).symm)
  simpa [hz] using low

section
variable {k A} {P : Type} [CommRing P] [Algebra k P]
    {f : P →ₐ[k] A} {I : Ideal P}

theorem powers_le_comap (h : Ideal.comap f (maximalIdeal A) = I) (n : ℕ) :
    I ^ n ≤ Ideal.comap f (maximalIdeal A ^ n) := by
  rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow]
  exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr h.ge) n

theorem lift_truncation [FormallySmooth k A]
    (h : Ideal.comap f (maximalIdeal A) = I) (surj : Function.Surjective f)
    {n : ℕ} (hn : n ≠ 0) :
    ∃ a : A →ₐ[k] P ⧸ I ^ n, ∀ b : A, ∀ p : P, Ideal.Quotient.mk (I ^ n) p = a b →
      f p - b ∈ maximalIdeal A ^ n := by
  let J := maximalIdeal A
  let g := Ideal.quotientMapₐ (J ^ n) f (powers_le_comap h n)
  have gs : Function.Surjective g := by
    intro x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p,rfl⟩ := surj b
    exact ⟨Ideal.Quotient.mk _ p, rfl⟩
  have gnil : IsNilpotent (RingHom.ker g) := by
    have le : RingHom.ker g ≤ I.map (Ideal.Quotient.mk (I ^ n)) := by
      intro x hx
      obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
      apply Ideal.mem_map_of_mem
      rw [← h,Ideal.mem_comap]
      change Ideal.Quotient.mk (J ^ n) (f p) = 0 at hx
      exact Ideal.pow_le_self hn (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    refine ⟨n,eq_bot_iff.mpr ((Ideal.pow_right_mono le n).trans ?_)⟩
    rw [← Ideal.map_pow,Ideal.map_quotient_self]
  let r := Ideal.Quotient.mkₐ k (J ^ n)
  refine ⟨FormallySmooth.liftOfSurjective r g gs gnil, ?_⟩
  intro b p hp
  apply Ideal.Quotient.eq.mp
  exact (congrArg g hp).trans (FormallySmooth.liftOfSurjective_apply r g gs gnil b)

theorem detected (h : Ideal.comap f (maximalIdeal A) = I)
    {n m : ℕ} (hm : m ≤ n) {p : P} {b : A} (hp : f p - b ∈ maximalIdeal A ^ n)
    (low : p ∈ I ^ m) : b ∈ maximalIdeal A ^ m := by
  have hb : f p ∈ maximalIdeal A ^ m := powers_le_comap h m low
  simpa only [sub_sub_cancel] using sub_mem hb (Ideal.pow_le_pow_right hm hp)

end

theorem order_of_zero_product [FormallySmooth k A]
    (h : Function.Surjective (algebraMap k (ResidueField A))) {x y : A} (xy : x * y = 0)
    (m n : ℕ) : x ∈ maximalIdeal A ^ m ∨ y ∈ maximalIdeal A ^ n := by
  by_cases hn : m+n = 0
  · simp [(Nat.add_eq_zero_iff.mp hn).1]
  have co := coordinates_comap k A
  obtain ⟨a,ha⟩ := lift_truncation co (coordinates_surjective k A h) hn
  obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective (a x)
  obtain ⟨q,hq⟩ := Ideal.Quotient.mk_surjective (a y)
  have he : p*q ∈ idealOfVars (maximalIdeal A) k ^ (m+n) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul,hp,hq,← map_mul,xy,map_zero]
  exact (product_order he).imp
    (detected co (Nat.le_add_right m n) (ha _ _ hp))
    (detected co (Nat.le_add_left n m) (ha _ _ hq))

theorem detected_nonzero [IsNoetherianRing A] {x : A} (hx : x ≠ 0) :
    ∃ m : ℕ, x ∉ maximalIdeal A ^ m := by
  by_contra! h
  apply hx
  rw [← Ideal.mem_bot,← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A)
    Ideal.IsPrime.ne_top', Ideal.mem_iInf]
  exact h

theorem domain [FormallySmooth k A] [IsNoetherianRing A]
    (h : Function.Surjective (algebraMap k (ResidueField A))) : IsDomain A := by
  haveI : NoZeroDivisors A := by
    constructor
    intro x y he
    by_contra! hxy
    obtain ⟨m,hm⟩ := detected_nonzero A hxy.1
    obtain ⟨n,hn⟩ := detected_nonzero A hxy.2
    exact (order_of_zero_product k A h he m n).elim hm hn
  exact NoZeroDivisors.to_isDomain _

end
end ConjectureE.SmoothDomain
