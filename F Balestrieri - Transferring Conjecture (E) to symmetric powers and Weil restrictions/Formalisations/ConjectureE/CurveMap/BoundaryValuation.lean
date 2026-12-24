import Mathlib.RingTheory.Valuation.LocalSubring

/-! # Integral units at the missing points of a curve

The ratio t/(t−1) and its inverse are regular in every valuation ring in
which t has a pole. Intersecting such rings gives integrality in the
local rings of the boundary, even when those rings are singular.
-/

open IsLocalRing
namespace ConjectureE.CurveMap
noncomputable section
universe u

variable {F R : Type u} [Field F] [CommRing R] [IsDomain R]
    [IsLocalRing R] [Ring.KrullDimLE 1 R] [Algebra R F] [IsFractionRing R F]

/-- Any proper valuation subring of the function field containing a
one-dimensional local domain is centered at its closed point. -/
theorem local_of_notMem (V : ValuationSubring F) (i : R →+* V)
    (hi : ∀ a, (i a : F) = algebraMap R F a) {z : F} (hz : z ∉ V) :
    IsLocalHom i := by
  apply ((local_hom_TFAE i).out 0 4).mpr
  apply eq_maximalIdeal
  apply Ideal.IsPrime.isMaximal_of_ne_bot (Ideal.comap_isPrime _ _)
  intro h
  obtain ⟨a,b,hb,eq⟩ := IsFractionRing.div_surjective R z
  have ub : IsUnit (i b) := notMem_maximalIdeal.mp fun hm => by
    have mem : b ∈ Ideal.comap i (maximalIdeal V) := hm
    rw [h] at mem
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hb) mem
  apply hz
  rw [← eq, ← hi, ← hi, div_eq_mul_inv]
  apply mul_mem (i a).property
  obtain ⟨u,hu⟩ := ub
  rw [← hu]
  change (V.subtype ↑u)⁻¹ ∈ V
  rw [← map_units_inv V.subtype]
  exact (u⁻¹ : Vˣ).val.property

/-- It suffices to test integrality in the valuation rings dominating
the given one-dimensional local ring. -/
theorem integral_of_local_test (R : Type u) [CommRing R] [IsDomain R]
    [IsLocalRing R] [Ring.KrullDimLE 1 R] [Algebra R F] [IsFractionRing R F] (z : F)
    (test : ∀ (V : ValuationSubring F) (i : R →+* V),
      (∀ a, (i a : F) = algebraMap R F a) → IsLocalHom i → z ∈ V) :
    _root_.IsIntegral R z := by
  by_contra hn
  haveI : IsIntegrallyClosedIn (integralClosure R F).toSubring F :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure R F) F)
  obtain ⟨V,h,hz⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (show z ∉ (integralClosure R F).toSubring from hn)
  let i : R →+* V := (algebraMap R F).codRestrict V fun a => h (isIntegral_algebraMap)
  exact hz (test V i (fun _ => rfl) (local_of_notMem V i (fun _ => rfl) hz))

theorem ratio_at_pole (V : ValuationSubring F) {t : F} (h : t ∉ V) :
    t / (t - 1) ∈ V ∧ (t / (t - 1))⁻¹ ∈ V := by
  have h' : t - 1 ∉ V := fun ht => h (by simpa using add_mem ht V.one_mem)
  have ht : t ≠ 0 := fun e => h (e ▸ V.zero_mem)
  have ht' : t - 1 ≠ 0 := fun e => h' (e ▸ V.zero_mem)
  constructor
  · rw [show t / (t - 1) = 1 + (t - 1)⁻¹ by field_simp; ring]
    exact add_mem V.one_mem ((V.mem_or_inv_mem _).resolve_left h')
  · rw [inv_div, show (t - 1) / t = 1 - t⁻¹ by field_simp]
    exact V.sub_mem V.one_mem ((V.mem_or_inv_mem _).resolve_left h)

end
end ConjectureE.CurveMap
