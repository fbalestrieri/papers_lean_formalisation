import ConjectureE.PrimeDensity.PrimeFibres
import ConjectureE.PrimeDensity.AbsoluteFrobenius

/-! # Separation of Frobenius elements outside finitely many primes -/

open NumberField Ideal Filter Topology
namespace ConjectureE.PrimeDensity
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {L : Type} [Field L] [NumberField L]

theorem large_prime (m : ℕ) : ∀ᶠ p : Nat.Primes in cofinite, m < p.val := by
  apply eventually_cofinite.mpr
  simpa only [not_lt] using (Set.finite_Iic m).preimage
    (show Function.Injective (fun p : Nat.Primes => p.val) from Subtype.val_injective).injOn

/-- A nonzero algebraic integer survives above all sufficiently large primes. -/
theorem avoids_integer {x : 𝓞 L} (h : x ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ Q ∈ overPrimes L p, x ∉ Q := by
  let I := span ({x} : Set (𝓞 L))
  have ne : absNorm I ≠ 0 := mt absNorm_eq_zero_iff.mp (mt span_singleton_eq_bot.mp h)
  filter_upwards [large_prime (absNorm I)] with p hp Q hq hx
  have d : Q ∣ I := dvd_iff_le.mpr ((span_singleton_le_iff_mem Q).mpr hx)
  obtain ⟨pos,e⟩ := norm_over L p hq
  have le : p.val ≤ absNorm Q := by
    rw [e]
    simpa only [pow_one] using Nat.pow_le_pow_right p.property.pos (show 1 ≤ _ from pos)
  exact hp.not_ge (le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) (map_dvd absNorm d)))

theorem distinguish {σ τ : Gal(L/ℚ)} (ne : σ ≠ τ) : ∃ a : 𝓞 L, σ • a ≠ τ • a := by
  by_contra! h
  have eq : σ.toRingEquiv.toRingHom = τ.toRingEquiv.toRingHom :=
    IsFractionRing.ringHom_ext (A := 𝓞 L) fun x => congrArg (algebraMap (𝓞 L) L) (h x)
  exact ne (AlgEquiv.ext fun a => DFunLike.congr_fun eq a)

/-- Distinct Galois elements give distinct reductions on the integers.
We do not need a discriminant or a choice of integral basis. -/
def Separated (L : Type) [Field L] [NumberField L] (p : Nat.Primes) : Prop :=
  ∀ σ τ : Gal(L/ℚ), ∀ Q ∈ overPrimes L p, IsArithFrobAt ℤ σ Q → IsArithFrobAt ℤ τ Q → σ = τ

theorem separated (L : Type) [Field L] [NumberField L] :
    ∀ᶠ p in cofinite, Separated L p := by
  unfold Separated
  refine eventually_all.mpr fun σ => eventually_all.mpr fun τ => ?_
  by_cases he : σ = τ
  · exact Eventually.of_forall fun _ _ _ _ _ => he
  obtain ⟨a,ha⟩ := distinguish he
  filter_upwards [avoids_integer (sub_ne_zero.mpr ha)] with p H Q hq hs ht
  exact False.elim (H Q hq (Ideal.Quotient.eq.mp
    ((Ideal.Quotient.eq.mpr (hs a)).trans (Ideal.Quotient.eq.mpr (ht a)).symm)))

variable [IsGalois ℚ L]

theorem frob_exists (p : Nat.Primes) (Q : Ideal (𝓞 L)) (h : Q ∈ overPrimes L p) :
    ∃ σ : Gal(L/ℚ), IsArithFrobAt ℤ σ Q := by
  haveI := maximal_over L p h
  haveI : Finite (ℤ ⧸ under ℤ Q) := (absNorm_ne_zero_iff _).mp
    (by rw [below_eq L p h]; exact p.property.ne_zero)
  exact rational_frobenius Q

open Classical in
def frob (p : Nat.Primes) (Q : Ideal (𝓞 L)) : Gal(L/ℚ) :=
  if h : Q ∈ overPrimes L p then (frob_exists p Q h).choose else 1

theorem frob_spec (p : Nat.Primes) {Q : Ideal (𝓞 L)} (h : Q ∈ overPrimes L p) :
    IsArithFrobAt ℤ (frob p Q) Q := by
  rw [frob,dif_pos h]
  exact (frob_exists p Q h).choose_spec

end
end ConjectureE.PrimeDensity
