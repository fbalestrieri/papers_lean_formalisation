/- Adapted for Lean and mathlib 4.30.0 in the Conjecture E project. -/
/-
Copyright (c) 2026 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Valuation.Discrete.RankOne


/-!
# Ramification theory for valuations

- `A` is a Dedekind domain with field of fractions `K`.
- `B` is a Dedekind domain with field of fractions `L`.
- `L` is a field extension of `K`.
- `v` is a height one prime ideal of `A`.
- `w` is a height one prime ideal of `B` lying over `v`.

This file establishes the relationship between the adic valuation on `K` associated to `v` and the
adic valuation on `L` associated to `w`, in terms of the ramification index.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

open WithZero Ideal.IsDedekindDomain Valuation.IsRankOneDiscrete

section AKLB

variable {A K : Type*} (L : Type*) {B : Type*}
variable [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B] [Algebra A B]
  [Module.IsTorsionFree A B]
variable [Field K] [Field L] [Algebra K L]
variable [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L]
variable [Algebra B L] [IsFractionRing B L] [IsScalarTower A B L]
variable (v : HeightOneSpectrum A) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal]

theorem intValuation_liesOver (x : A) :
    v.intValuation x ^ (w.asIdeal.ramificationIdx' A) =
      w.intValuation (algebraMap A B x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [← Ideal.ramificationIdx_eq_ramificationIdx' v.asIdeal w.asIdeal v.ne_bot]
    simp [ramificationIdx_ne_zero_of_liesOver w.asIdeal v.ne_bot]
  rw [intValuation_eq_exp_neg_multiplicity v hx, intValuation_eq_exp_neg_multiplicity w (by simpa),
    ← Set.image_singleton, ← Ideal.map_span, exp_neg, exp_neg, inv_pow, ← exp_nsmul,
    Int.nsmul_eq_mul, inv_inj, exp_inj, ← Nat.cast_mul, Nat.cast_inj]
  refine multiplicity_eq_of_emultiplicity_eq_some ?_ |>.symm
  replace hx : Ideal.span {x} ≠ ⊥ := by simp [hx]
  rw [← Ideal.ramificationIdx_eq_ramificationIdx' v.asIdeal w.asIdeal v.ne_bot]
  rw [emultiplicity_map_eq_ramificationIdx_mul hx v.irreducible w.irreducible w.ne_bot,
    Nat.cast_mul, (FiniteMultiplicity.of_prime_left v.prime hx).emultiplicity_eq_multiplicity]

theorem valuation_liesOver (x : K) :
    v.valuation K x ^ w.asIdeal.ramificationIdx' A =
      w.valuation L (algebraMap K L x) := by
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  simp [valuation_of_algebraMap, div_pow, ← IsScalarTower.algebraMap_apply A K L,
    IsScalarTower.algebraMap_apply A B L, intValuation_liesOver v w]

variable (K)

theorem uniformContinuous_algebraMap_liesOver :
    UniformContinuous (algebraMap (WithVal (v.valuation K)) (WithVal (w.valuation L))) := by
  refine uniformContinuous_of_continuousAt_zero _ ?_
  rw [ContinuousAt, map_zero,
    (Valued.hasBasis_nhds_zero (WithVal (v.valuation K)) ℤᵐ⁰).tendsto_iff
      (Valued.hasBasis_nhds_zero (WithVal (w.valuation L)) ℤᵐ⁰)]
  intro γ _
  let δ : ℤᵐ⁰ := MonoidWithZeroHom.ValueGroup₀.embedding γ.val
  have hδ : 0 < δ := Units.zero_lt (Units.map MonoidWithZeroHom.ValueGroup₀.embedding.toMonoidHom γ)
  obtain ⟨y,hy⟩ := v.valuation_surjective K (min 1 δ)
  let a := WithVal.toVal (v.valuation K) y
  let r := (Valued.v : Valuation (WithVal (v.valuation K)) ℤᵐ⁰)
  have hr : r a = min 1 δ := hy
  have ha : r.restrict a ≠ 0 := by
    intro he
    have hu := r.embedding_restrict a
    rw [he, map_zero, hr] at hu
    exact (lt_min zero_lt_one hδ).ne hu
  refine ⟨Units.mk0 _ ha, trivial, fun x hx => ?_⟩
  have hlt : v.valuation K x.ofVal < min 1 δ :=
    (r.restrict_lt_iff.mp (show r.restrict x < r.restrict a from hx)).trans_eq hr
  apply (Valuation.restrict_lt_iff_lt_embedding _).mpr
  change w.valuation L (algebraMap K L x.ofVal) < δ
  rw [← valuation_liesOver L v w]
  have hne : w.asIdeal.ramificationIdx' A ≠ 0 := by
    rw [← Ideal.ramificationIdx_eq_ramificationIdx' v.asIdeal w.asIdeal v.ne_bot]
    exact ramificationIdx_ne_zero_of_liesOver w.asIdeal v.ne_bot
  exact (pow_le_of_le_one zero_le (hlt.trans_le (min_le_left ..)).le hne).trans_lt
    (hlt.trans_le (min_le_right ..))

end AKLB

end IsDedekindDomain.HeightOneSpectrum
