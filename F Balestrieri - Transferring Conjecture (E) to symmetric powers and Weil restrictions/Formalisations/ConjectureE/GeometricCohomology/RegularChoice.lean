import Mathlib.RingTheory.Regular.LinearMap

/-! # Perturbing a parameter by a power of a regular element -/

namespace ConjectureE.GeometricCohomology.Parameters
noncomputable section

open IsLocalRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {x y : R} {u v : List R}

variable [IsNoetherianRing R] [Module.Finite R M] [Algebra ℚ R]

/-- On a finite module a regular direction avoids every associated prime.
Thus only finitely many rational shifts in that direction can be bad. -/
theorem perturb (hy : IsSMulRegular M y) (x : R) :
    ∃ c : R, IsSMulRegular M (x + c * y) := by
  let bad (P : Ideal R) := {c : ℚ | x + algebraMap ℚ R c * y ∈ P}
  have hf : (⋃ P ∈ associatedPrimes R M, bad P).Finite := by
    refine (associatedPrimes.finite R M).biUnion fun P hP => Set.Subsingleton.finite ?_
    have hne : y ∉ P := by
      intro h
      have hh : y ∈ ⋃ p ∈ associatedPrimes R M, (p : Set R) :=
        Set.mem_iUnion₂.mpr ⟨P, hP, h⟩
      rw [biUnion_associatedPrimes_eq_compl_regular] at hh
      exact hh hy
    intro c hc d hd
    change x + algebraMap ℚ R c * y ∈ P at hc
    change x + algebraMap ℚ R d * y ∈ P at hd
    have h := P.sub_mem hc hd
    rw [add_sub_add_left_eq_sub, ← sub_mul, ← map_sub] at h
    have hcd := (IsAssociatedPrime.isPrime hP).mem_or_mem h |>.resolve_right hne
    by_contra e
    exact (IsAssociatedPrime.isPrime hP).ne_top (P.eq_top_of_isUnit_mem hcd
      ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr e)).map _))
  obtain ⟨c, hc⟩ := hf.exists_notMem
  refine ⟨algebraMap ℚ R c, ?_⟩
  by_contra h
  have hh : x + algebraMap ℚ R c * y ∈ ⋃ p ∈ associatedPrimes R M, (p : Set R) := by
    rw [biUnion_associatedPrimes_eq_compl_regular]
    exact h
  obtain ⟨P, hP, hmem⟩ := Set.mem_iUnion₂.mp hh
  exact hc (Set.mem_iUnion₂.mpr ⟨P, hP, hmem⟩)

/-- Replace a parameter by a regular one, without changing the ideal
it generates with the remaining parameters. The coefficient is a unit
because the regular direction lies in the Jacobson radical. -/
theorem adjust (J : Ideal R) (hx : x ∈ (⊥ : Ideal R).jacobson)
    (hy : y ∈ (⊥ : Ideal R).jacobson) (h : y ∈ Ideal.span {x} ⊔ J)
    (hr : IsSMulRegular M y) :
    ∃ z ∈ (⊥ : Ideal R).jacobson, IsSMulRegular M z ∧
      ∃ t : R, IsUnit t ∧ z - t * x ∈ J := by
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.mp h
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp ha
  obtain ⟨c, hc⟩ := perturb (hr.pow 2) x
  refine ⟨_, Ideal.add_mem _ hx (Ideal.mul_mem_left _ c (Ideal.pow_mem_of_mem _ hy 2 (by decide))),
    hc, y * (c * a) + 1, Ideal.mem_jacobson_bot.mp hy _, ?_⟩
  convert J.mul_mem_left (c * y) hb using 1
  rw [← e]
  ring

end
end ConjectureE.GeometricCohomology.Parameters
