import ConjectureE.PrimeDensity.FrobeniusSeparation

/-! # Degree-one primes in intermediate fields and arithmetic Frobenius -/

open NumberField Ideal Filter Topology
namespace ConjectureE.PrimeDensity
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {L : Type} [Field L] [NumberField L]

open Polynomial

theorem finite_card_of_pow {A : Type} [CommRing A] [IsDomain A] [Finite A]
    (p : Nat.Primes) (h : ∀ a : A, a ^ p.val = a) : Nat.card A ≤ p.val := by
  letI := Fintype.ofFinite A
  have H := card_le_degree_of_subset_roots (R := A) (p := X ^ p.val - X)
    (Z := Finset.univ) fun x _ => by
      rw [mem_roots',IsRoot,eval_sub,eval_pow,eval_X,h,sub_self]
      refine ⟨?_,rfl⟩
      intro he
      have ne := p.property.one_lt.ne
      simpa [ne,ne.symm] using congrArg (fun F : Polynomial A => F.coeff 1) he
  rw [Finset.card_univ,← Nat.card_eq_fintype_card] at H
  exact H.trans ((natDegree_sub_le ..).trans (by
    simp [max_eq_left p.property.one_lt.le]))

variable [IsGalois ℚ L] (K : IntermediateField ℚ L) (p : Nat.Primes)
    {Q : Ideal (𝓞 L)}

omit [IsGalois ℚ L] in
theorem under_over (hq : Q ∈ overPrimes L p) :
    under (𝓞 K) Q ∈ overPrimes K p := by
  haveI := maximal_over L p hq
  haveI := (mem_over L p Q).mp hq |>.2
  exact (mem_over K p _).mpr ⟨(Ideal.IsMaximal.under (𝓞 K) Q).isPrime,
    ⟨(over_def Q (primeBase p)).trans (under_under Q).symm⟩⟩

omit [IsGalois ℚ L] in
theorem frob_exponent (hq : Q ∈ overPrimes L p) (σ : Gal(L/ℚ)) :
    IsArithFrobAt ℤ σ Q ↔ ∀ x : 𝓞 L, σ • x - x ^ p.val ∈ Q := by
  have e : Nat.card (ℤ ⧸ under ℤ Q) = p.val := below_eq L p hq
  change (∀ x : 𝓞 L, σ • x - x ^ Nat.card (ℤ ⧸ under ℤ Q) ∈ Q) ↔ _
  rw [e]

/-- Every element of the residue field of a fixed intermediate field
is a root of X^p-X. -/
theorem degree_of_fixed (hq : Q ∈ overPrimes L p)
    (hf : frob p Q ∈ K.fixingSubgroup) : absNorm (under (𝓞 K) Q) = p.val := by
  let P := under (𝓞 K) Q
  have hp := under_over K p hq
  haveI : P.IsMaximal := maximal_over K p hp
  haveI : Finite (𝓞 K ⧸ P) := (absNorm_ne_zero_iff P).mp
    (mt absNorm_eq_zero_iff.mp (prime_ne_zero (K := K) ⟨P,inferInstance⟩))
  have small : absNorm P ≤ p.val := by
    apply finite_card_of_pow (A := 𝓞 K ⧸ P)
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow]
    symm
    apply Ideal.Quotient.eq.mpr
    rw [mem_under,map_sub,map_pow]
    let b := algebraMap (𝓞 K) (𝓞 L) a
    have e : frob p Q • b = b :=
      RingOfIntegers.ext ((K.mem_fixingSubgroup_iff _).mp hf _ (a : K).property)
    have H := (frob_exponent p hq _).mp (frob_spec p hq) b
    rwa [e] at H
  obtain ⟨hi,he⟩ := norm_over K p hp
  exact le_antisymm small (he.symm ▸ (by
    simpa only [pow_one] using Nat.pow_le_pow_right p.property.pos
      (show 1 ≤ (primeBase p).inertiaDeg P from hi)))

/-- Conversely a relative Frobenius over a residue field of order p
is an absolute Frobenius. Separation identifies it with our choice. -/
theorem fixed_of_degree (sep : Separated L p) (hq : Q ∈ overPrimes L p)
    (he : absNorm (under (𝓞 K) Q) = p.val) : frob p Q ∈ K.fixingSubgroup := by
  haveI := maximal_over L p hq
  haveI : Finite (𝓞 K ⧸ under (𝓞 K) Q) :=
    (absNorm_ne_zero_iff _).mp (he.symm ▸ p.property.ne_zero)
  obtain ⟨σ,hs⟩ := absolute_frobenius K Q
  have e : Nat.card (𝓞 K ⧸ under (𝓞 K) Q) = p.val := he
  rw [e] at hs
  have hf : IsArithFrobAt ℤ (σ.restrictScalars ℚ) Q :=
    (frob_exponent p hq _).mpr hs
  rw [sep _ _ Q hq (frob_spec p hq) hf]
  exact (K.fixingSubgroupEquiv.symm σ).property

theorem trivial_inertia (sep : Separated L p) (hq : Q ∈ overPrimes L p) :
    Nat.card (Q.inertia Gal(L/ℚ)) = 1 := by
  refine Nat.card_eq_one_iff_exists.mpr ⟨1,fun σ => Subtype.ext ?_⟩
  have H := frob_spec p hq
  have he : IsArithFrobAt ℤ (σ.val * frob p Q) Q := by
    refine (frob_exponent p hq _).mpr fun x => ?_
    have h₁ : σ.val • (frob p Q • x) - frob p Q • x ∈ Q := σ.property _
    rw [mul_smul]
    exact Ideal.Quotient.eq.mp ((Ideal.Quotient.eq.mpr h₁).trans
      (Ideal.Quotient.eq.mpr ((frob_exponent p hq _).mp H x)))
  exact mul_right_cancel ((sep _ _ Q hq he H).trans (one_mul _).symm)

theorem index_one (sep : Separated L p) (hq : Q ∈ overPrimes L p) :
    (primeBase p).ramificationIdx Q = 1 := by
  haveI := maximal_over L p hq
  haveI := (mem_over L p Q).mp hq |>.2
  haveI : Finite (ℤ ⧸ primeBase p) := (absNorm_ne_zero_iff _).mp
    (by rw [base_norm]; exact p.property.ne_zero)
  letI := Ideal.Quotient.field (primeBase p)
  letI := Ideal.Quotient.field Q
  haveI : Finite (𝓞 L ⧸ Q) := (absNorm_ne_zero_iff Q).mp
    (mt absNorm_eq_zero_iff.mp (prime_ne_zero (K := L) ⟨Q,inferInstance⟩))
  rw [← ramificationIdxIn_eq_ramificationIdx (primeBase p) Q Gal(L/ℚ),
    ← card_inertia_eq_ramificationIdxIn (G := Gal(L/ℚ)) _ (base_ne_bot p) Q]
  exact trivial_inertia p sep hq

end
end ConjectureE.PrimeDensity
