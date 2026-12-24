import ConjectureE.PrimeDensity.FixedFieldPrimes
import ConjectureE.PrimeDensity.CyclicAverage

/-! # Counting Frobenius elements in a subgroup by multiplicativity of degrees -/

open NumberField Ideal Filter Topology
namespace ConjectureE.PrimeDensity
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {L : Type} [Field L] [NumberField L]

open Classical

variable (K : IntermediateField ℚ L) (p : Nat.Primes) [IsGalois ℚ L]

/-- Give each prime of L the weight of its residue degree over ℚ. -/
def frobSum (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (p : Nat.Primes) : (Gal(L/ℚ) → ℝ) →+ ℝ where
  toFun f := ∑ Q ∈ overPrimes L p, ((primeBase p).inertiaDeg Q : ℝ) * f (frob p Q)
  map_zero' := by simp
  map_add' f g := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]

omit [IsGalois ℚ L] in
theorem relative_fibre {P : Ideal (𝓞 K)} (hp : P ∈ overPrimes K p) :
    (overPrimes L p).filter (fun Q => under (𝓞 K) Q = P) =
      IsDedekindDomain.primesOverFinset P (𝓞 L) := by
  haveI := maximal_over K p hp
  haveI := (mem_over K p P).mp hp |>.2
  have n : P ≠ ⊥ := prime_ne_zero (K := K) ⟨P,inferInstance⟩
  ext Q
  rw [Finset.mem_filter,mem_over,IsDedekindDomain.mem_primesOverFinset_iff n]
  constructor
  · rintro ⟨⟨a,_⟩,e⟩
    exact ⟨a,⟨e.symm⟩⟩
  · rintro ⟨a,b⟩
    exact ⟨⟨a,LiesOver.trans Q P (primeBase p)⟩,(over_def Q P).symm⟩

theorem relative_degrees (sep : Separated L p) {P : Ideal (𝓞 K)} (hp : P ∈ overPrimes K p)
    (norm : absNorm P = p.val) :
    ∑ Q ∈ (overPrimes L p).filter (fun Q => under (𝓞 K) Q = P),
      (primeBase p).inertiaDeg Q = Module.finrank K L := by
  haveI := maximal_over K p hp
  haveI := (mem_over K p P).mp hp |>.2
  have n : P ≠ ⊥ := prime_ne_zero (K := K) ⟨P,inferInstance⟩
  have deg : (primeBase p).inertiaDeg P = 1 :=
    (Nat.pow_right_inj p.property.one_lt).mp
      (((norm_over K p hp).2.symm.trans norm).trans (pow_one _).symm)
  rw [← sum_ramification_inertia (𝓞 L) K L n,← relative_fibre K p hp]
  apply Finset.sum_congr rfl
  intro Q hQ
  obtain ⟨hq,he⟩ := Finset.mem_filter.mp hQ
  haveI := maximal_over L p hq
  haveI : Q.LiesOver P := ⟨he.symm⟩
  have idx : P.ramificationIdx Q = 1 := Nat.eq_one_of_mul_eq_one_left
    ((ramificationIdx_algebra_tower' (primeBase p) P Q).symm.trans (index_one p sep hq))
  rw [inertiaDeg_algebra_tower (primeBase p) P Q,deg,idx]

theorem fixed_sum (sep : Separated L p) {P : Ideal (𝓞 K)} (hp : P ∈ overPrimes K p) :
    ∑ Q ∈ (overPrimes L p).filter (fun Q => under (𝓞 K) Q = P),
      ((primeBase p).inertiaDeg Q : ℝ) * inside K.fixingSubgroup (frob p Q) =
      if absNorm P = p.val then (Module.finrank K L : ℝ) else 0 := by
  split
  · rename_i h
    rw [← relative_degrees K p sep hp h,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro Q hQ
    obtain ⟨hq,he⟩ := Finset.mem_filter.mp hQ
    have H := fixed_of_degree K p sep hq (by rw [he,h])
    rw [inside,if_pos H,mul_one]
  rename_i h
  refine Finset.sum_eq_zero fun Q hQ => ?_
  obtain ⟨hq,he⟩ := Finset.mem_filter.mp hQ
  have H : frob p Q ∉ K.fixingSubgroup := fun hg =>
    h ((congrArg (fun I : Ideal (𝓞 K) => absNorm I) he.symm).trans (degree_of_fixed K p hq hg))
  rw [inside,if_neg H,mul_zero]

theorem subgroup_count (sep : Separated L p) :
    frobSum L p (inside K.fixingSubgroup) = (Module.finrank K L : ℝ) * degreeOne K p := by
  change (∑ Q ∈ overPrimes L p, ((primeBase p).inertiaDeg Q : ℝ) *
    inside K.fixingSubgroup (frob p Q)) = _
  rw [← Finset.sum_fiberwise_of_maps_to (g := under (𝓞 K)) (t := overPrimes K p)
    (fun _ => under_over K p),mul_comm,degreeOne,← nsmul_eq_mul,← Finset.sum_const,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ hp => fixed_sum K p sep hp

theorem subgroup_mean (H : Subgroup Gal(L/ℚ)) :
    Mean (fun q => frobSum L q (inside H)) (Nat.card H) := by
  let T := IntermediateField.fixedField H
  have h := (degree_one_mean T).mul (Module.finrank T L)
  rw [mul_one,show Module.finrank T L = Nat.card H from
    IntermediateField.finrank_fixedField_eq_card H] at h
  apply h.congr
  filter_upwards [separated L] with q sep
  have e := subgroup_count T q sep
  rw [show T.fixingSubgroup = H from IntermediateField.fixingSubgroup_fixedField H,
    show Module.finrank T L = Nat.card H from IntermediateField.finrank_fixedField_eq_card H] at e
  exact e.symm

/-- Weak Chebotarev over ℚ. For infinitely many rational primes one
can choose a prime upstairs at which Frobenius generates exactly the
specified cyclic subgroup. In particular any prescribed automorphism is
a nonnegative power of geometric Frobenius at such a prime. -/
theorem cyclic_frobenius (g : Gal(L/ℚ)) :
    ∃ᶠ q : Nat.Primes in cofinite, Separated L q ∧
      ∃ Q ∈ overPrimes L q, ∃ σ : Gal(L/ℚ), IsArithFrobAt ℤ σ Q ∧
        Subgroup.zpowers σ = Subgroup.zpowers g ∧ ∃ n : ℕ, σ⁻¹ ^ n = g := by
  letI := Fintype.ofFinite Gal(L/ℚ)
  have H := frequent_generators (frobSum L) subgroup_mean g
  apply (H.and_eventually (separated L)).mono
  rintro q ⟨h,sep⟩
  change (∑ Q ∈ overPrimes L q, ((primeBase q).inertiaDeg Q : ℝ) *
    generates (Subgroup.zpowers g) (frob q Q)) ≠ 0 at h
  obtain ⟨Q,hq,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have he : Subgroup.zpowers (frob q Q) = Subgroup.zpowers g := by
    by_contra he
    rw [generates,if_neg he,mul_zero] at hn
    contradiction
  refine ⟨sep,Q,hq,_,frob_spec q hq,he,?_⟩
  have hg : g ∈ Subgroup.zpowers (frob q Q)⁻¹ := by rw [Subgroup.zpowers_inv,he]; exact Subgroup.mem_zpowers _
  exact (isOfFinOrder_of_finite _).mem_powers_iff_mem_zpowers.mpr hg

end
end ConjectureE.PrimeDensity
