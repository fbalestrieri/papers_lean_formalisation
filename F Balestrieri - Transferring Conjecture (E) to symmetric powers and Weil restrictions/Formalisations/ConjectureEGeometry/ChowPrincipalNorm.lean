import Mathlib.RingTheory.Ideal.Norm.RelNorm

/-! # Prime factor cycles and norms of ideals

For a finite extension of Dedekind domains with perfect base fraction field,
pushing the prime factor cycle of an ideal by residue degrees gives the factor
cycle of its relative norm. The formula specializes to principal ideals.
-/
open UniqueFactorizationMonoid Module
namespace ConjectureEGeometry.ChowPrincipalNorm
noncomputable section
universe u v
variable (R : Type u) [CommRing R] [IsDomain R] [IsDedekindDomain R]

/-- We record the multiplicity at a prime as the coefficient of its ideal.
All ideals outside the height-one support of I have coefficient zero. -/
def factorCycle (I : Ideal R) : FreeAbelianGroup (Ideal R) :=
  ((normalizedFactors I).map FreeAbelianGroup.of).sum

omit [IsDomain R] in
theorem factorCycle_of_prime (P : Ideal R) (hP : Prime P) :
    factorCycle R P = FreeAbelianGroup.of P := by
  simp [factorCycle, normalizedFactors_irreducible hP.irreducible, normalize_eq]

omit [IsDomain R] in
theorem factorCycle_mul (I J : Ideal R) (hi : I ≠ 0) (hj : J ≠ 0) :
    factorCycle R (I*J) = factorCycle R I + factorCycle R J := by
  simp [factorCycle, normalizedFactors_mul hi hj]

omit [IsDomain R] in
theorem factorCycle_prime_power (P : Ideal R) (hP : Prime P) (n : ℕ) :
    factorCycle R (P^n) = n • FreeAbelianGroup.of P := by
  simp [factorCycle, normalizedFactors_of_irreducible_pow hP.irreducible, normalize_eq]

/-- The factor cycle of a nonzero fraction is independent of its presentation. -/
private theorem principal_independent {a b c d : R} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (eq : algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b =
          algebraMap R (FractionRing R) c / algebraMap R (FractionRing R) d) :
    factorCycle R (Ideal.span {a}) - factorCycle R (Ideal.span {b}) =
    factorCycle R (Ideal.span {c}) - factorCycle R (Ideal.span {d}) := by
  have inj := IsFractionRing.injective R (FractionRing R)
  have e := (div_eq_div_iff (by simpa only [map_zero] using inj.ne hb) (by simpa only [map_zero] using inj.ne hd)).mp eq
  rw [← map_mul,← map_mul] at e
  have spanEq := congrArg (fun x : R => factorCycle R (Ideal.span {x})) (inj e)
  simp only [← Ideal.span_singleton_mul_span_singleton] at spanEq
  have nz {z : R} (hz : z ≠ 0) : (Ideal.span {z} : Ideal R) ≠ 0 := fun h => hz (Ideal.span_singleton_eq_bot.mp h)
  rw [factorCycle_mul _ _ _ (nz ha) (nz hd), factorCycle_mul _ _ _ (nz hc) (nz hb)] at spanEq
  exact sub_eq_sub_iff_add_eq_add.mpr spanEq

omit [IsDedekindDomain R] in
private theorem represents (x : (FractionRing R)ˣ) :
    ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ algebraMap R _ a / algebraMap R _ b = (x : FractionRing R) := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective R (x : FractionRing R)
  exact ⟨a,b, fun h => x.ne_zero (by simpa [h] using e.symm),mem_nonZeroDivisors_iff_ne_zero.mp hb,e⟩

def principal (x : (FractionRing R)ˣ) : FreeAbelianGroup (Ideal R) :=
  factorCycle R (Ideal.span {(represents R x).choose}) -
    factorCycle R (Ideal.span {(represents R x).choose_spec.choose})

theorem principal_of_div {x : (FractionRing R)ˣ} (a b : R) (ha : a ≠ 0) (hb : b ≠ 0)
    (e : algebraMap R _ a / algebraMap R _ b = (x : FractionRing R)) :
    principal R x = factorCycle R (Ideal.span {a}) - factorCycle R (Ideal.span {b}) := by
  obtain ⟨hc,hd,rep⟩ := (represents R x).choose_spec.choose_spec
  exact principal_independent R hc hd ha hb (rep.trans e.symm)

variable (S : Type v) [CommRing S] [IsDomain S] [IsDedekindDomain S]
variable [Algebra R S] [Module.Finite R S] [IsTorsionFree R S]
attribute [local instance] FractionRing.liftAlgebra

/-- On prime ideals this is κ(P)/κ(p) times the contracted prime. -/
def push : FreeAbelianGroup (Ideal S) →+ FreeAbelianGroup (Ideal R) :=
  FreeAbelianGroup.lift fun P => (P.under R).inertiaDeg P • FreeAbelianGroup.of (P.under R)

/-- Ideal-theoretic norm formula simultaneously at every prime of R. -/
theorem push_factorCycle [PerfectField (FractionRing R)] (I : Ideal S) :
    push R S (factorCycle S I) = factorCycle R (Ideal.relNorm R I) := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => rw [map_zero]; simp only [factorCycle, normalizedFactors_zero, Multiset.map_zero, Multiset.sum_zero, map_zero]
  | h₂ I hI => simp [factorCycle, normalizedFactors_of_isUnit hI, normalizedFactors_of_isUnit (hI.map (Ideal.relNorm R))]
  | h₃ I P hI hP ih =>
    let p := P.under R
    haveI : P.IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
    haveI : p.IsMaximal := inferInstanceAs (P.under R).IsMaximal
    have hp : p ≠ 0 := by
      intro eq
      haveI : P.LiesOver (⊥ : Ideal R) := by change P.LiesOver (0 : Ideal R); rw [← eq]; infer_instance
      exact hP.ne_zero (Ideal.eq_bot_of_liesOver_bot R P)
    have prime : Prime p := Ideal.prime_of_isPrime hp inferInstance
    have eq := Ideal.relNorm_eq_pow_of_isMaximal P p
    have nr : Ideal.relNorm R I ≠ 0 := fun h => hI ((Ideal.relNorm_eq_bot_iff).mp h)
    rw [factorCycle_mul S _ _ hP.ne_zero hI, map_add, ih, map_mul, eq,
      factorCycle_mul R _ _ (pow_ne_zero _ hp) nr, factorCycle_of_prime S _ hP, factorCycle_prime_power R _ prime]
    simp [push,p]

theorem push_integral_principal [PerfectField (FractionRing R)] (a : S) :
    push R S (factorCycle S (Ideal.span {a})) = factorCycle R (Ideal.span {Algebra.intNorm R S a}) := by
  rw [push_factorCycle, Ideal.relNorm_singleton]

end
end ConjectureEGeometry.ChowPrincipalNorm
