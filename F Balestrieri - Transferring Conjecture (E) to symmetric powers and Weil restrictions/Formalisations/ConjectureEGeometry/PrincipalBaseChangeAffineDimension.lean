import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field

/-! # Krull dimension under integral injections

Going up lifts finite chains of primes. Incomparability ensures that
contraction preserves their strictness.
-/
namespace ConjectureEGeometry.PrincipalBaseChange
open scoped TensorProduct

/-- An integral injective ring map preserves Krull dimension. -/
theorem ringKrullDim_of_integral_injective {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (inj : Function.Injective f) (hf : f.IsIntegral) : ringKrullDim S = ringKrullDim R := by
  letI : Algebra R S := f.toAlgebra
  haveI : Algebra.IsIntegral R S := ⟨hf⟩
  let c := PrimeSpectrum.comap f
  have contract : StrictMono c := fun p q h => Ideal.IsIntegral.comap_lt_comap (R := R) (I := p.asIdeal) (J := q.asIdeal) h
  have chain (d : LTSeries (PrimeSpectrum R)) :
      ∃ s : LTSeries (PrimeSpectrum S), s.length = d.length ∧ c s.last = d.last := by
    induction d using RelSeries.inductionOn' with
    | singleton p =>
      have ker : (⊥ : Ideal S).comap (algebraMap R S) ≤ p.asIdeal := by
        change (⊥ : Ideal S).comap f ≤ p.asIdeal
        rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp inj]
        exact bot_le
      obtain ⟨q, _, prime, above⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal (⊥ : Ideal S) ker
      exact ⟨RelSeries.singleton _ ⟨q, prime⟩, rfl, PrimeSpectrum.ext above⟩
    | snoc d p hp ih =>
      obtain ⟨s, len, above⟩ := ih
      have lt : c s.last < p := above ▸ hp
      obtain ⟨q, hle, prime, hq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime p.asIdeal s.last.asIdeal lt.le
      let Q : PrimeSpectrum S := ⟨q, prime⟩
      have eq : c Q = p := PrimeSpectrum.ext hq
      have hlt : s.last < Q := lt_of_le_of_ne hle fun e => lt.ne ((congrArg c e).trans eq)
      exact ⟨s.snoc Q hlt, by simp [RelSeries.snoc, len], by simpa using eq⟩
  apply le_antisymm (Order.krullDim_le_of_strictMono _ contract)
  apply iSup_le
  intro d
  obtain ⟨s, h, _⟩ := chain d
  rw [← h]
  exact Order.LTSeries.length_le_krullDim s

end ConjectureEGeometry.PrincipalBaseChange
