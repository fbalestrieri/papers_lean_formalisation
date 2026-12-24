import ConjectureE.PrimeDensity.IdealEuler
import Mathlib.RingTheory.Ideal.Int

/-! # The finite fibres of prime ideals over rational primes -/

open NumberField Ideal Filter Topology
namespace ConjectureE.PrimeDensity
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable (K : Type) [Field K] [NumberField K]

abbrev primeBase (p : Nat.Primes) : Ideal ℤ := span {(p.val : ℤ)}

instance base_maximal (p : Nat.Primes) : (primeBase p).IsMaximal := by
  haveI : Fact p.val.Prime := ⟨p.property⟩
  exact Int.ideal_span_isMaximal_of_prime _

theorem base_ne_bot (p : Nat.Primes) : primeBase p ≠ ⊥ :=
  mt span_singleton_eq_bot.mp (Int.ofNat_ne_zero.mpr p.property.ne_zero)

theorem base_norm (p : Nat.Primes) : absNorm (primeBase p) = p.val := by
  simpa only [absNorm_apply] using Int.card_ideal_quot p.val

abbrev overPrimes (p : Nat.Primes) : Finset (Ideal (𝓞 K)) :=
  IsDedekindDomain.primesOverFinset (primeBase p) (𝓞 K)

theorem card_over (p : Nat.Primes) :
    (overPrimes K p).card ≤ Module.finrank ℚ K :=
  card_primesOverFinset_le_finrank (𝓞 K) ℚ K (base_ne_bot p)

theorem mem_over (p : Nat.Primes) (I : Ideal (𝓞 K)) :
    I ∈ overPrimes K p ↔ I.IsPrime ∧ I.LiesOver (primeBase p) :=
  IsDedekindDomain.mem_primesOverFinset_iff (base_ne_bot p) (𝓞 K)

theorem maximal_over (p : Nat.Primes) {I : Ideal (𝓞 K)} (h : I ∈ overPrimes K p) :
    I.IsMaximal := by
  obtain ⟨_,_⟩ := (mem_over K p I).mp h
  exact Ideal.IsMaximal.of_liesOver_isMaximal I (primeBase p)

theorem norm_over (p : Nat.Primes) {I : Ideal (𝓞 K)} (h : I ∈ overPrimes K p) :
    0 < (primeBase p).inertiaDeg I ∧
      absNorm I = p.val ^ (primeBase p).inertiaDeg I := by
  obtain ⟨_,_⟩ := (mem_over K p I).mp h
  exact ⟨inertiaDeg_pos' _ _,absNorm_eq_pow_inertiaDeg' _ p.property⟩

theorem below_eq (p : Nat.Primes) {I : Ideal (𝓞 K)} (h : I ∈ overPrimes K p) :
    absNorm (under ℤ I) = p.val := by
  obtain ⟨_,_⟩ := (mem_over K p I).mp h
  rw [← over_def I (primeBase p),base_norm]

def forgetBelow (z : Σ p : Nat.Primes, ↥(overPrimes K p)) : PrimeIdeal K :=
  ⟨z.2.val,maximal_over K z.1 z.2.property⟩

theorem forget_bijective : Function.Bijective (forgetBelow K) := by
  constructor
  · rintro ⟨p,P⟩ ⟨q,Q⟩ h
    have e : P.val = Q.val := congrArg (fun z : PrimeIdeal K => z.val) h
    have ep : p = q := Subtype.ext (by
      rw [← below_eq K p P.property,← below_eq K q Q.property,e])
    subst q
    exact congrArg (Sigma.mk p) (Subtype.ext e)
  · intro P
    haveI : P.val.IsMaximal := P.property
    haveI : NeZero P.val := ⟨prime_ne_zero P⟩
    let p : Nat.Primes := ⟨_,Nat.absNorm_under_prime P.val⟩
    have h : P.val ∈ overPrimes K p := (mem_over K p _).mpr
      ⟨P.property.isPrime,Int.liesOver_span_absNorm _⟩
    exact ⟨⟨p,⟨P.val,h⟩⟩,rfl⟩

def degreeOne (p : Nat.Primes) : ℕ := ((overPrimes K p).filter (fun I => absNorm I = p.val)).card

def localLog (s : ℝ) (p : Nat.Primes) := ∑ I ∈ overPrimes K p, logFactor s (absNorm I)

theorem prime_euler {s : ℝ} (h : 1 < s)
    (hs : Summable (fun I : Ideal (𝓞 K) => weight s (absNorm I))) :
    HasSum (localLog K s) (Real.log (zeta K s)) := by
  let e := Equiv.ofBijective _ (forget_bijective K)
  apply (e.hasSum_iff.mpr (ideal_euler h hs)).sigma
  intro p
  have eq : localLog K s p = ∑ I : ↥(overPrimes K p), logFactor s (absNorm I.val) :=
    Finset.sum_subtype _ (fun _ => Iff.rfl) _
  rw [eq]
  exact hasSum_fintype _

theorem localLog_sub (s : ℝ) (p : Nat.Primes) :
    localLog K s p - degreeOne K p * logFactor s p.val =
    ∑ I ∈ overPrimes K p, if absNorm I = p.val then 0 else logFactor s (absNorm I) := by
  rw [localLog,degreeOne,← nsmul_eq_mul,← Finset.sum_const,Finset.sum_filter,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro I _
  split
  · rename_i h
    rw [h,sub_self]
  exact sub_zero _

end
end ConjectureE.PrimeDensity
