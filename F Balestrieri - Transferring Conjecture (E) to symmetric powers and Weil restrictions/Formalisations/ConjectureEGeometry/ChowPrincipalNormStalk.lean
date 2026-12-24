import ConjectureEGeometry.ChowPrincipalNorm
import ConjectureEGeometry.PrincipalBaseChangeBranchStalks
import Mathlib.Logic.Equiv.PartialEquiv

/-! # Local coefficients of normalized affine principal cycles

The prime-ideal formula for the norm uses a factor count.  We identify that
integer with the order used to define principal divisors on actual curve stalks.
-/
open AlgebraicGeometry CategoryTheory IsLocalRing UniqueFactorizationMonoid
namespace ConjectureEGeometry.ChowPrincipalNorm
noncomputable section
attribute [local instance] Classical.decEq
universe u

variable {R : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
variable {S : Type*} [CommRing S] [IsLocalRing S] [Algebra R S]

omit [IsDomain R] in
private theorem map_eq_pow (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime S p]
    (I : Ideal R) (hi : I ≠ 0) :
    I.map (algebraMap R S) = maximalIdeal S ^ (normalizedFactors I).count p := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact False.elim (hi rfl)
  | h₂ I hI =>
    have ht : I = ⊤ := Ideal.isUnit_iff.mp hI
    subst I
    simpa [normalizedFactors_of_isUnit hI] using (Ideal.map_top (algebraMap R S))
  | h₃ I P hI hP ih =>
    rw [Ideal.map_mul, normalizedFactors_mul hP.ne_zero hI, normalizedFactors_irreducible hP.irreducible,
      normalize_eq, Multiset.count_add, pow_add, ih hI]
    by_cases h : P = p
    · subst P; simp [IsLocalization.AtPrime.map_eq_maximalIdeal p S]
    · have hmax := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
      have hn : ¬ P ≤ p := fun le => h (hmax.eq_of_le Ideal.IsPrime.ne_top' le)
      rw [IsLocalization.AtPrime.map_eq_top_of_not_le (S := S) hn]
      simp [Ne.symm h, Ideal.one_eq_top]

omit [IsDomain R] in
theorem coeff_factorCycle (p I : Ideal R) :
    FreeAbelianGroup.coeff p (factorCycle R I) = ((normalizedFactors I).count p : ℤ) := by
  unfold factorCycle
  induction normalizedFactors I using Multiset.induction with
  | empty => simp
  | cons P t ih =>
    by_cases eq : P = p
    · subst P; simp [FreeAbelianGroup.coeff] at ih ⊢; omega
    · simp [Ne.symm eq, FreeAbelianGroup.coeff] at ih ⊢; omega

variable [IsDomain S] [IsDiscreteValuationRing S]

omit [IsDomain R] in
theorem coeff_factorCycle_eq_ord (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime S p]
    (a : R) (ha : a ≠ 0) :
    FreeAbelianGroup.coeff p (factorCycle R (Ideal.span {a})) = ((Ring.ord S (algebraMap R S a)).toNat : ℤ) := by
  rw [coeff_factorCycle]
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible S
  have h := map_eq_pow (S := S) p (Ideal.span {a}) (fun e => ha (Ideal.span_singleton_eq_bot.mp e))
  rw [Ideal.map_span, Set.image_singleton, hπ.maximalIdeal_eq, Ideal.span_singleton_pow] at h
  rw [Ring.ord_eq_of_associated (Ideal.span_singleton_eq_span_singleton.mp h),
    Ring.ord_pow (mem_nonZeroDivisors_iff_ne_zero.mpr hπ.ne_zero), Ring.ord_of_irreducible hπ]
  simp

end
end ConjectureEGeometry.ChowPrincipalNorm
