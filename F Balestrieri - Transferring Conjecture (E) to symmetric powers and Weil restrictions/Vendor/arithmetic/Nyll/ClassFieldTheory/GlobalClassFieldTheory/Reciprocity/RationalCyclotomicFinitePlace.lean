/- Adapted for Lean and mathlib 4.30.0 in the Conjecture E project. -/
/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.Rational
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FiniteIdeleArtin
public import Nyll.GaloisCohomology.Kummer.Concrete.Cyclotomic.RationalCyclotomicField
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

/-!
# Unramified finite places of rational cyclotomic levels

This file connects the cyclotomic ramification-index formula over `ℤ`
to the finite-place completions used by the global Artin map.  A rational
prime outside the conductor is unramified at the actual chosen extension
of its normalized finite-place absolute value.
-/



@[expose] public section
attribute [local instance low] DivisionRing.toRatAlgebra

open scoped NumberField
open NumberField IsDedekindDomain

noncomputable section

namespace GlobalClassFieldTheory
namespace Reciprocity

local instance (q : Nat.Primes) : Fact q.1.Prime :=
  ⟨q.2⟩

/-- The height-one prime of `𝓞 ℚ` indexed by `q` lies over the principal
prime ideal `(q)` of `ℤ`. -/
theorem rationalPrime_liesOver_integerSpan
    (q : Nat.Primes) :
    (RayClass.rationalPrime q).asIdeal.LiesOver
      (Ideal.span {(q.1 : ℤ)}) := by
  constructor
  change
    Ideal.span {(q.1 : ℤ)} =
      (RayClass.rationalPrime q).asIdeal.comap
        (algebraMap ℤ (𝓞 ℚ))
  rw [← RayClass.natGenerator_rationalPrime q,
    Rat.HeightOneSpectrum.span_natGenerator]
  have hAlgebraMap :
      (algebraMap ℤ (𝓞 ℚ)) =
        (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm.toRingHom :=
    Subsingleton.elim _ _
  rw [hAlgebraMap]
  exact Ideal.map_comap_of_equiv _

/-- The centre of the chosen finite-place extension in a rational
cyclotomic level is algebraically unramified away from the level. -/
theorem rationalCyclotomicLevel_isUnramifiedAt_chosenFinitePlaceCentre
    (m : ℕ+) (q : Nat.Primes)
    (hq : ¬ q.1 ∣ (m : ℕ)) :
    Algebra.IsUnramifiedAt (𝓞 ℚ)
      (finitePlaceExtensionCentre
        (K := ℚ)
        (L := KummerTheory.rationalCyclotomicLevel m)
        (RayClass.rationalPrime q)
        (chosenFinitePlaceExtension
          (L := KummerTheory.rationalCyclotomicLevel m)
          (RayClass.rationalPrime q))).asIdeal := by
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    RayClass.rationalPrime q
  let L :=
    KummerTheory.rationalCyclotomicLevel m
  let W :=
    finitePlaceExtensionCentre
      (K := ℚ) (L := L) v
      (chosenFinitePlaceExtension (L := L) v)
  change Algebra.IsUnramifiedAt (𝓞 ℚ) W.asIdeal
  let hWv : W.asIdeal.LiesOver v.asIdeal :=
    finitePlaceExtensionCentre_liesOver
      (K := ℚ) (L := L) v
      (chosenFinitePlaceExtension (L := L) v)
  let hvq :
      v.asIdeal.LiesOver (Ideal.span {(q.1 : ℤ)}) := by
    dsimp only [v]
    exact rationalPrime_liesOver_integerSpan q
  letI : IsScalarTower ℤ (𝓞 ℚ) (𝓞 L) :=
    IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := 𝓞 ℚ) (A := 𝓞 L) (Subsingleton.elim _ _)
  let p : Ideal ℤ := Ideal.span {(q.1 : ℤ)}
  letI : W.asIdeal.LiesOver p := Ideal.LiesOver.trans W.asIdeal v.asIdeal p
  have hp : p ≠ ⊥ := by
    unfold p
    rw [Ne,Ideal.span_singleton_eq_bot]
    exact_mod_cast q.2.ne_zero
  have hAbsolute : p.ramificationIdx W.asIdeal = 1 :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd
      q.1 L W.asIdeal (hK := KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension m) hq
  have hTower : p.ramificationIdx W.asIdeal =
        p.ramificationIdx v.asIdeal * v.asIdeal.ramificationIdx W.asIdeal :=
    Ideal.ramificationIdx_algebra_tower (Ideal.map_ne_bot_of_ne_bot v.ne_bot)
      (Ideal.map_ne_bot_of_ne_bot hp) (by
        rw [Ideal.map_le_iff_le_comap, Ideal.over_def W.asIdeal v.asIdeal])
  apply (Algebra.isUnramifiedAt_iff_of_isDedekindDomain W.ne_bot).mpr
  rw [← W.asIdeal.over_def v.asIdeal]
  exact Nat.eq_one_of_mul_eq_one_left (hTower.symm.trans hAbsolute)

/-- A rational cyclotomic level is unramified at every chosen finite
place whose underlying rational prime does not divide the level. -/
theorem rationalCyclotomicLevel_chosenFinitePlaceIsUnramified
    (m : ℕ+) (q : Nat.Primes)
    (hq : ¬ q.1 ∣ (m : ℕ)) :
    ChosenFinitePlaceIsUnramified
      (K := ℚ)
      (L := KummerTheory.rationalCyclotomicLevel m)
      (RayClass.rationalPrime q) := by
  apply chosenFinitePlaceIsUnramified_of_isUnramifiedAt
  exact
    rationalCyclotomicLevel_isUnramifiedAt_chosenFinitePlaceCentre
      m q hq

end Reciprocity
end GlobalClassFieldTheory
