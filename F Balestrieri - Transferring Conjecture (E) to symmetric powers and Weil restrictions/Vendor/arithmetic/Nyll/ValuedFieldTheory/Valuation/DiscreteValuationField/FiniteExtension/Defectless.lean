/- Adapted for Lean and mathlib 4.30.0 in the Conjecture E project. -/
/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.Extensions
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.NumberTheory.RamificationInertia.Basic

/-!
# Defectlessness from a finite extension of valuation rings

The local Dedekind fundamental identity only needs discretely valued fields.
Completeness and Henselianity play no role once the target valuation ring is a
finite module over the base valuation ring.
-/

@[expose] public section

noncomputable section

namespace ValuationTheory.DiscreteValuationField.ValuedExtension

universe u v w x

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]

/-- A valued extension of discretely valued fields is defectless when its
target valuation ring is finite over the base valuation ring. -/
theorem isDefectless_of_moduleFinite
    (base : DVF.{u, v} K) (target : DVF.{w, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.valuationSubring target.valuationSubring]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    IsDefectless base target := by
  classical
  let : FaithfulSMul base.valuationSubring target.valuationSubring :=
    FaithfulSMul.of_field_isFractionRing
      base.valuationSubring target.valuationSubring K L
  have hprimes :=
    IsLocalRing.primesOver_eq target.valuationSubring base.maximalIdeal_ne_bot
  have H : IsDedekindDomain.primesOverFinset base.maximalIdeal target.valuationSubring =
      {target.maximalIdeal} := by
    apply Finset.coe_injective
    rw [IsDedekindDomain.coe_primesOverFinset base.maximalIdeal_ne_bot, hprimes, Finset.coe_singleton]
  change Module.finrank K L =
    Ideal.ramificationIdx base.maximalIdeal target.maximalIdeal *
      base.maximalIdeal.inertiaDeg target.maximalIdeal
  simpa only [H, Finset.sum_singleton] using
    (Ideal.sum_ramification_inertia target.valuationSubring K L base.maximalIdeal_ne_bot).symm

end ValuationTheory.DiscreteValuationField.ValuedExtension

end
