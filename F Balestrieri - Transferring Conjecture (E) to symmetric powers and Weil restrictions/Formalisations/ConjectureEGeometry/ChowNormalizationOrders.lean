import ConjectureEGeometry.ChowFiniteBranches

/-! # Singular orders as sums of orders on the normalization

For a finite Dedekind overring of a one-dimensional Noetherian local domain,
CRT identifies the length of the section cut out by a with the weighted sum of
the orders of a at the height-one prime factors upstairs.
-/
open AlgebraicGeometry IsLocalRing UniqueFactorizationMonoid
namespace ConjectureEGeometry.ChowFiniteOrder
noncomputable section
universe u v
variable (A : Type u) [CommRing A] [IsLocalRing A]
variable (B : Type v) [CommRing B] [IsDomain B] [IsDedekindDomain B] [Algebra A B] [Module.Finite A B]
attribute [local instance] Classical.decEq Ideal.Quotient.field

omit [IsDomain B] [IsDedekindDomain B] in
private theorem local_normalizedBranch (P : Ideal B) [P.IsMaximal] :
    IsLocalHom (algebraMap A (Localization.AtPrime P)) := by
  apply (IsLocalRing.isLocalHom_iff_comap_closedPoint _).mpr
  apply PrimeSpectrum.ext
  change (maximalIdeal (Localization.AtPrime P)).under A = maximalIdeal A
  rw [← Ideal.under_under (A := A) (B := B) (maximalIdeal (Localization.AtPrime P)), IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime P) P, eq_maximalIdeal (inferInstance : (P.under A).IsMaximal)]

/-- The length over the base of a thickened prime is its thickness times
that of its residue field, even when the base is singular. -/
theorem length_prime_power (P : Ideal B) (hP : Prime P) (n : ℕ) :
    Module.length A (B ⧸ P^n) = n * Module.length A (B ⧸ P) := by
  letI : P.IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
  let T := Localization.AtPrime P
  haveI := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hP.ne_zero T
  haveI := local_normalizedBranch A B P
  let e := (IsLocalization.AtPrime.equivQuotMaximalIdealPow P T n).restrictScalars A
  let residue : (B ⧸ P) ≃ₐ[B] T ⧸ maximalIdeal T :=
    { IsLocalization.AtPrime.equivQuotMaximalIdeal P T with commutes' := fun _ => rfl }
  let e₁ := residue.restrictScalars A
  rw [e.toLinearEquiv.length_eq, e₁.toLinearEquiv.length_eq, IsLocalRing.length_restrictScalars A T]
  change _ = _ * Module.length A (ResidueField T)
  rw [Module.length_eq_of_surjective (M := ResidueField T) (residue_surjective (R := A))]
  congr 1
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible T
  rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow]
  change Ring.ord T (π ^ n) = n
  rw [Ring.ord_pow (mem_nonZeroDivisors_of_ne_zero hπ.ne_zero),Ring.ord_of_irreducible hπ]
  simp

/-- Prime-factor expression for the length of any nonzero ideal quotient,
as a module over the possibly singular base. -/
theorem length_eq_factor_sum (I : Ideal B) (hi : I ≠ ⊥) :
    Module.length A (B ⧸ I) = ∑ P : (factors I).toFinset,
      ((factors I).count P.val : ℕ∞) * Module.length A (B ⧸ P.val) := by
  classical
  let e := IsDedekindDomain.quotientEquivPiFactors hi
  let e' : (B ⧸ I) ≃ₐ[B] _ := { e with commutes' := IsDedekindDomain.quotientEquivPiFactors_mk hi }
  rw [(e'.restrictScalars A).toLinearEquiv.length_eq, Module.length_pi_of_fintype]
  apply Finset.sum_congr rfl
  exact fun P _ => length_prime_power A B P.val (prime_of_factor _ (Multiset.mem_toFinset.mp P.prop)) _

end
end ConjectureEGeometry.ChowFiniteOrder
