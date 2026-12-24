import ConjectureEGeometry.ChowParameterExact
import ConjectureEGeometry.ChowEulerPrimeQuotients
import ConjectureEGeometry.ChowGenericMultiplicity
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

/-! # Associativity of order on nonreduced curves

Prime-filtration induction compares two additive functions on finite
modules. At a minimal prime a cyclic prime quotient contributes its
ordinary order; at every other prime its Euler characteristic is zero.
Applied to the ring itself, this gives the generic lengths as weights.
-/
open LinearMap
namespace ConjectureEGeometry.PrincipalBaseChange
open GenericMultiplicity
noncomputable section
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {R : Type u} [CommRing R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
local instance : Fintype (minimalPrimes R) := (minimalPrimes.finite_of_isNoetherianRing R).fintype
local instance (p : minimalPrimes R) : p.val.IsPrime := p.property.isPrime

private abbrev branchOrder (t : R) (p : minimalPrimes R) := Ring.ord (R ⧸ p.val) (Ideal.Quotient.mk p.val t)

omit [IsNoetherianRing R] [Ring.KrullDimLE 1 R] in
private theorem localLength_subsingleton (p : minimalPrimes R) (M : Type v) [AddCommGroup M] [Module R M] [Subsingleton M] :
    localLength p M = 0 := Module.length_eq_zero

/-- The parameter Euler characteristic on a finite module is its generic
length-weighted sum of orders on the irreducible components. -/
theorem parameterEuler_minimalPrimes (t : R) (ht : t ∈ nonZeroDivisors R)
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    parameterEuler R t M = ∑ p : minimalPrimes R,
      ((localLength p M).toNat : ℤ) * ((branchOrder t p).toNat : ℤ) := by
  classical
  let motive (N : Type v) [AddCommGroup N] [Module R N] [Module.Finite R N] :=
    parameterEuler R t N = ∑ p : minimalPrimes R, ((localLength p N).toNat : ℤ) * ((branchOrder t p).toNat : ℤ)
  apply IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R (motive := motive) inferInstance
  · intro N _ _ _ _
    change parameterEuler R t N = _
    simp [parameterEuler, localLength_subsingleton, Module.length_eq_zero]
  · intro N _ _ _ q e
    change parameterEuler R t N = _
    rw [parameterEuler_equiv t e]
    by_cases hq : q.asIdeal ∈ minimalPrimes R
    · let p₀ : minimalPrimes R := ⟨q.asIdeal,hq⟩
      rw [parameterEuler_quotient_minimal t ht q hq]
      symm
      apply Eq.trans (Finset.sum_eq_single p₀ ?_ (by simp))
      · rw [localLength_quotientEquiv p₀ q e, if_pos rfl]
        simp [branchOrder,p₀]
      · intro p _ hne
        have h : p.val ≠ q.asIdeal := fun he => hne (Subtype.ext he)
        simp only [localLength_quotientEquiv p q e, if_neg h, ENat.toNat_zero, Nat.cast_zero, zero_mul]
    · rw [parameterEuler_quotient_nonminimal t q hq]
      symm
      apply Finset.sum_eq_zero
      intro p _
      have h : p.val ≠ q.asIdeal := fun he => hq (he ▸ p.property)
      simp only [localLength_quotientEquiv p q e, if_neg h, ENat.toNat_zero, Nat.cast_zero, zero_mul]
  · intro L _ _ _ N _ _ _ P _ _ _ f g hf hg ex hL hP
    change parameterEuler R t N = _
    rw [parameterEuler_add t ht f g hf hg ex, hL, hP, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [localLength_add p f g hf hg ex, ENat.toNat_add (localLength_ne_top p) (localLength_ne_top p), Nat.cast_add, add_mul]

omit [IsNoetherianRing R] [Ring.KrullDimLE 1 R] in
private theorem ordSelf (t : R) (ht : t ∈ nonZeroDivisors R) :
    parameterEuler R t R = ((Ring.ord R t).toNat : ℤ) := by
  have hk : ker (times t R) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    exact fun x hx => mem_nonZeroDivisors_iff_left.mp ht x hx
  have hc : range (times t R) = Ideal.span {t} := by
    ext x; rw [Ideal.mem_span_singleton]; exact ⟨fun ⟨b,h⟩ => ⟨b,h.symm⟩,fun ⟨b,h⟩ => ⟨b,h.symm⟩⟩
  unfold parameterEuler
  rw [hk, hc, Module.length_bot, ENat.toNat_zero, Nat.cast_zero, sub_zero, Ring.ord]

/-- The order on any one-dimensional noetherian ring, including rings with
nilpotents, is weighted by the lengths of its local rings at minimal primes. -/
theorem ord_eq_sum_minimalPrime_lengths (t : R) (ht : t ∈ nonZeroDivisors R) :
    Ring.ord R t = ∑ p : minimalPrimes R, Module.length (Localization.AtPrime p.val) (Localization.AtPrime p.val) *
      Ring.ord (R ⧸ p.val) (Ideal.Quotient.mk p.val t) := by
  classical
  have he := (ordSelf t ht).symm.trans (parameterEuler_minimalPrimes t ht R)
  have he' : (Ring.ord R t).toNat = ∑ p : minimalPrimes R, (localLength p R).toNat * (branchOrder t p).toNat := by
    exact_mod_cast he
  rw [← ENat.coe_toNat (Ring.ord_ne_top ht), he', Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro p _
  letI : Ring.KrullDimLE 1 (R ⧸ p.val) := Ring.krullDimLE_iff.mpr ((ringKrullDim_le_of_surjective (Ideal.Quotient.mk p.val) (Ideal.Quotient.mk_surjective)).trans (Ring.krullDimLE_iff.mp (inferInstance : Ring.KrullDimLE 1 R)))
  have regular : Ideal.Quotient.mk p.val t ∈ nonZeroDivisors (R ⧸ p.val) :=
    mem_nonZeroDivisors_of_ne_zero (fun he => notMem_nonZeroDivisors_of_mem_mem_minimalPrimes (Ideal.Quotient.eq_zero_iff_mem.mp he) p.property ht)
  rw [Nat.cast_mul, ENat.coe_toNat (localLength_ne_top p), ENat.coe_toNat (Ring.ord_ne_top regular), localLength_self]

end
end ConjectureEGeometry.PrincipalBaseChange
