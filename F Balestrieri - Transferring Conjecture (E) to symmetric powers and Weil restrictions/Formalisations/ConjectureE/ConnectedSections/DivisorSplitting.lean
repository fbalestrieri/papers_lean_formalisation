import ConjectureE.ConnectedSections.DualScale
import ConjectureE.ConnectedSections.PowerSeriesPatching
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Filtration

/-! # The obstruction to splitting a divisor finite over a polynomial base -/

open PowerSeries
namespace ConjectureE.ConnectedSections
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

theorem vanish_after_inverting {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    {I : Ideal A} {a r : A} (ha : a ∉ I.radical)
    (h : ∀ n : ℕ, 0 < n → ∃ e : ℕ, a ^ e * r ∈ I ^ n) : r = 0 := by
  let B := Localization.Away a
  let f := algebraMap A B
  have hn : a ≠ 0 := fun eq => ha (eq.symm ▸ I.radical.zero_mem)
  have H := powers_le_nonZeroDivisors_of_noZeroDivisors hn
  haveI := IsLocalization.isDomain_of_le_nonZeroDivisors B H
  have ne : I.map f ≠ ⊤ := by
    apply (IsLocalization.map_algebraMap_ne_top_iff_disjoint (.powers a) B I).mpr
    apply Set.disjoint_left.mpr
    rintro z ⟨e,rfl⟩ hz
    exact ha ⟨e,hz⟩
  apply IsLocalization.injective B H
  rw [map_zero,← Ideal.mem_bot,← Ideal.iInf_pow_eq_bot_of_isDomain _ ne]
  refine (Submodule.mem_iInf _).mpr ?_
  intro n
  by_cases hn : n = 0
  · rw [hn,pow_zero,Ideal.one_eq_top]; trivial
  obtain ⟨e,he⟩ := h n (Nat.pos_of_ne_zero hn)
  have hh := Ideal.mem_map_of_mem f he
  rw [Ideal.map_pow,map_mul,map_pow,mul_comm] at hh
  exact ((I.map f ^ n).mul_unit_mem_iff_mem
    ((IsLocalization.Away.algebraMap_isUnit a).pow e)).mp hh

variable {S A : Type} [CommRing S] [IsDomain S] [DecompositionMonoid S]
    [CommRing A] [Algebra S⟦X⟧ A] [Module.Finite S⟦X⟧ A]
    {I J : Ideal A} {x y : S}

theorem scaled_patch (h : I * J ≤ Ideal.span {uniformizer S A})
    (hx : scalar A x ∈ (I ⊔ J).radical) (hy : scalar A y ∈ (I ⊔ J).radical)
    (nx : x ≠ 0) (cop : IsRelPrime x y) :
    ∃ (d : S⟦X⟧) (r : A), d ≠ 0 ∧ ∀ {a : S} {n : ℕ} (P : Split I J n a),
      uniformizer S A ^ n ∣ algebraMap S⟦X⟧ A d * P.u - scalar A a ^ P.e * r := by
  obtain ⟨d,m,v,l,hd,hl⟩ := dual_scale S⟦X⟧ A
  choose b hb using fun i => patch_series h (l i) hx hy nx cop
  refine ⟨d,∑ i, b i • v i,hd,?_⟩
  intro a n P
  rw [← Algebra.smul_def,← hl,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  obtain ⟨c,hc⟩ := hb i P
  rw [map_pow] at hc
  refine ⟨algebraMap S⟦X⟧ A c * v i,?_⟩
  rw [Algebra.smul_def,Algebra.smul_def,← mul_assoc,← sub_mul,scalar,uniformizer,
    ← map_pow,← map_mul,← map_sub,hc,map_mul,map_pow,mul_assoc]

/-- Two closed subsets covering the divisor cannot meet only where
both parameters vanish, provided each has points off that locus and
the indicated parameters are relatively prime. -/
theorem no_split [IsNoetherianRing S] [IsDomain A]
    (inj : Function.Injective (algebraMap S⟦X⟧ A))
    (h : I * J ≤ Ideal.span {uniformizer S A}) (hi : uniformizer S A ∈ I)
    (hj : uniformizer S A ∈ J)
    (hx : scalar A x ∈ (I ⊔ J).radical) (hy : scalar A y ∈ (I ⊔ J).radical)
    (nx : x ≠ 0) (cop : IsRelPrime x y)
    (left : ∃ a : S, scalar A a ∈ (I ⊔ J).radical ∧ scalar A a ∉ I.radical)
    (right : ∃ a : S, scalar A a ∈ (I ⊔ J).radical ∧ scalar A a ∉ J.radical) : False := by
  haveI := IsNoetherianRing.of_finite S⟦X⟧ A
  obtain ⟨d,r,hd,hr⟩ := scaled_patch h hx hy nx cop
  let D := algebraMap S⟦X⟧ A d
  obtain ⟨a,ha,na⟩ := left
  obtain ⟨b,hb,nb⟩ := right
  have r0 : r = 0 := by
    apply vanish_after_inverting na
    intro n hn
    obtain ⟨P⟩ := split_exists ha hn
    have H := (I ^ n).mem_of_dvd (hr P) (Ideal.pow_mem_pow hi n)
    have hh := sub_mem ((I ^ n).mul_mem_left D P.left) H
    exact ⟨P.e,by simpa only [D,sub_sub_cancel] using hh⟩
  have dr : D - r = 0 := by
    apply vanish_after_inverting nb
    intro n hn
    obtain ⟨P⟩ := split_exists hb hn
    have H := (J ^ n).mem_of_dvd (hr P) (Ideal.pow_mem_pow hj n)
    refine ⟨P.e,?_⟩
    rw [show scalar A b ^ P.e * (D - r) =
      (D * P.u - scalar A b ^ P.e * r) + D * P.v by rw [← P.eq]; ring]
    exact add_mem H ((J ^ n).mul_mem_left _ P.right)
  exact hd (inj ((sub_eq_zero.mp dr).trans (r0.trans (map_zero _).symm)))

end
end ConjectureE.ConnectedSections
