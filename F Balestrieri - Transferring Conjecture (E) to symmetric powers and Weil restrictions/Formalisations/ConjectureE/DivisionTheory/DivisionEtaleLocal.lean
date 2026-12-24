import ConjectureE.GeometricCohomology.LocalParameter

/-! # Localisation of a Noetherian normal domain at a height-one prime -/

namespace ConjectureE.DivisionTheory.Division
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

open scoped nonZeroDivisors TensorProduct KaehlerDifferential
open IsLocalRing
variable {k K L : Type} [Field k] [Field K] [Field L]
    {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

theorem normal_dvr [IsDomain S] [IsNoetherianRing S] [IsIntegrallyClosed S]
    (q : Ideal S) [q.IsPrime] (hq : q.height = 1) :
    IsDiscreteValuationRing (Localization.AtPrime q) := by
  let T := Localization.AtPrime q
  have he : (maximalIdeal T).height = 1 := by
    apply WithBot.coe_injective
    rw [maximalIdeal_height_eq_ringKrullDim,IsLocalization.AtPrime.ringKrullDim_eq_height q,hq]
  have h : ¬ IsField T := by
    rw [isField_iff_maximalIdeal_eq]
    intro e
    rw [e,Ideal.height_bot] at he
    exact zero_ne_one he
  suffices hi : IsIntegrallyClosed T ∧ ∃! P : Ideal T, P ≠ ⊥ ∧ P.IsPrime from
    ((IsDiscreteValuationRing.TFAE T h).out 3 0).mp hi
  refine ⟨isIntegrallyClosed_of_isLocalization T _ q.primeCompl_le_nonZeroDivisors,
    maximalIdeal T,⟨mt isField_iff_maximalIdeal_eq.mpr h,inferInstance⟩,?_⟩
  rintro P ⟨hn,hp⟩
  by_contra g
  have hm := Ideal.height_add_one_le_of_lt_of_isPrime
    (lt_of_le_of_ne (le_maximalIdeal hp.ne_top) g)
  have hl := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hn)
  rw [he] at hm
  rw [Ideal.height_bot,zero_add] at hl
  exact (by decide : ¬ (1 : ℕ∞) + 1 ≤ 1) ((add_le_add_left hl 1).trans hm)

end
end ConjectureE.DivisionTheory.Division
