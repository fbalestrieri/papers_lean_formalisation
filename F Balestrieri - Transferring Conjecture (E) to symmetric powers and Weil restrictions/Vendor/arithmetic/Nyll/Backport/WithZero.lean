/- Adapted for Lean and mathlib 4.30.0 in the Conjecture E project. -/
/-
Copyright (c) 2020 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau, Johan Commelin, Patrick Massot
-/
module

public import Mathlib.Algebra.Order.GroupWithZero.Canonical

@[expose] public section
namespace WithZero

lemma toAdd_unzero_eq_iff {α : Type*} {a : WithZero (Multiplicative α)} (h : a ≠ 0)
    (b : α) : (WithZero.unzero h).toAdd = b ↔ a = Multiplicative.ofAdd b :=
  ⟨fun k ↦ by subst k; exact (coe_unzero h).symm, fun k ↦ by subst k; rfl⟩

end WithZero
