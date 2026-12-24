import ConjectureEGeometry.ChowNormalizationDivisor
import Mathlib.RingTheory.Flat.TorsionFree

/-! # Weighted norms through a possibly singular base

For A → T → U, with T and U normal curve algebras finite over A, residue
weights measured over A commute with the prime-divisor push from U to T.
-/
open UniqueFactorizationMonoid
namespace ConjectureEGeometry.ChowFiniteOrder
noncomputable section
universe u v w
variable (A : Type u) [CommRing A]
variable (T : Type v) [CommRing T] [Algebra A T]
variable (U : Type w) [CommRing U] [Algebra T U] [Algebra A U] [IsScalarTower A T U] [Module.Finite T U]
attribute [local instance] Ideal.Quotient.field FractionRing.liftAlgebra

private theorem weight_max_comp (P : Ideal U) [P.IsMaximal] :
    residueWeights A U (.of P) = residueWeights A T (ChowPrincipalNorm.push T U (.of P)) := by
  let p := P.under T
  haveI : p.IsMaximal := inferInstanceAs (P.under T).IsMaximal
  let D := T ⧸ p
  let E := U ⧸ P
  let b := Module.finBasis D E
  have lengths := (b.equivFun.restrictScalars A).length_eq
  rw [Module.length_pi_of_fintype] at lengths
  have eq : Module.length A E = Module.finrank D E * Module.length A D := by
    simpa [nsmul_eq_mul] using lengths
  simp only [ChowPrincipalNorm.push,FreeAbelianGroup.lift_apply_of,map_nsmul,Ideal.inertiaDeg_algebraMap]
  change ((Module.length A E).toNat : ℤ) = Module.finrank D E • ((Module.length A D).toNat : ℤ)
  rw [eq,ENat.toNat_mul,ENat.toNat_coe,Nat.cast_mul,nsmul_eq_mul]

variable [IsDomain U] [IsDedekindDomain U]

theorem weight_factor_comp (I : Ideal U) :
    residueWeights A U (ChowPrincipalNorm.factorCycle U I) =
      residueWeights A T (ChowPrincipalNorm.push T U (ChowPrincipalNorm.factorCycle U I)) := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp only [ChowPrincipalNorm.factorCycle,normalizedFactors_zero,Multiset.map_zero,Multiset.sum_zero,map_zero]
  | h₂ I hI => simp [ChowPrincipalNorm.factorCycle,normalizedFactors_of_isUnit hI]
  | h₃ I P hI hP ih =>
    haveI : P.IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
    have fac : ChowPrincipalNorm.factorCycle U (P*I) = FreeAbelianGroup.of P + ChowPrincipalNorm.factorCycle U I := by
      simp [ChowPrincipalNorm.factorCycle, normalizedFactors_mul hP.ne_zero hI, normalizedFactors_irreducible hP.irreducible,normalize_eq]
    rw [fac,map_add,map_add,map_add,ih,weight_max_comp A T U P]

end
end ConjectureEGeometry.ChowFiniteOrder
