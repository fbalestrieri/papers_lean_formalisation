import ConjectureE.LocalApproximation.MonicCoefficients
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Valuation.LocalSubring

/-! # An auxiliary Eisenstein condition in the field of coefficients -/

open Polynomial WithZero
namespace ConjectureE.Transfer
open LocalApproximation
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {K : Type} [Field K] (v : Valuation K ℤᵐ⁰)

private theorem valuation_of_maximal {x : v.valuationSubring}
    (h : x ∈ IsLocalRing.maximalIdeal v.valuationSubring) : v x ≤ exp (-1) := by
  have ht := (v.mem_maximalIdeal_iff K).mp h
  by_cases hz : v x = 0
  · rw [hz]; exact zero_le
  rw [← exp_log hz, exp_le_exp]
  have hl := (log_lt_log hz one_ne_zero).mpr ht
  rw [log_one] at hl
  omega

private theorem valuation_of_square {x : v.valuationSubring}
    (h : x ∈ IsLocalRing.maximalIdeal v.valuationSubring ^ 2) : v x ≤ exp (-2) := by
  let I : Ideal v.valuationSubring :=
    { carrier := {t | v t ≤ exp (-2)}
      zero_mem' := by change v 0 ≤ _; rw [map_zero]; exact zero_le
      add_mem' := fun {a b} ha hb => le_trans (v.map_add a.val b.val) (max_le ha hb)
      smul_mem' := by
        intro a b hb
        change v (a.val * b.val) ≤ exp (-2)
        rw [map_mul]
        exact le_trans (mul_le_of_le_one_left (zero_le) a.property) hb }
  suffices IsLocalRing.maximalIdeal v.valuationSubring ^ 2 ≤ I from this h
  rw [pow_two,Ideal.mul_le]
  intro a ha b hb
  change v (a.val * b.val) ≤ exp (-2)
  rw [map_mul,show (-2 : ℤ) = -1 + -1 by decide,exp_add]
  exact mul_le_mul' (valuation_of_maximal v ha) (valuation_of_maximal v hb)

/-- If every coefficient below the leading one has valuation exactly one
(in additive notation), Eisenstein applies after passage to the valuation
ring. No global integrality condition is needed at the other places. -/
theorem irreducible_of_uniformizer_coefficients {d : ℕ} (hd : 0 < d) (a : Fin d → K)
    (ha : ∀ i, v (a i) = exp (-1)) : Irreducible (monicForm a) := by
  have ht : exp (-1 : ℤ) < 1 := by rw [← exp_zero,exp_lt_exp]; decide
  let b : Fin d → v.valuationSubring := fun i =>
    ⟨a i,(v.mem_valuationSubring_iff _).mpr ((ha i).le.trans ht.le)⟩
  let P := IsLocalRing.maximalIdeal v.valuationSubring
  have hP : P.IsPrime := inferInstance
  have h : (monicForm b).IsEisensteinAt P := by
    refine (form_monic b).isEisensteinAt_of_mem_of_notMem hP.ne_top ?_ ?_
    · intro i hi
      rw [form_degree] at hi
      rw [form_low b i hi]
      exact (v.mem_maximalIdeal_iff K).mpr ((ha _).trans_lt ht)
    · rw [form_low b 0 hd]
      intro hm
      have hh : v (a ⟨0,hd⟩) ≤ exp (-2) := valuation_of_square v hm
      rw [ha,exp_le_exp] at hh
      omega
  have hb := h.irreducible hP (form_monic b).isPrimitive ((form_degree b).symm ▸ hd)
  have he := ((form_monic b).irreducible_iff_irreducible_map_fraction_map (K := K)).mp hb
  rw [form_map] at he
  exact he

end
end ConjectureE.Transfer
