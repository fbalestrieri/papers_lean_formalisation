/- Adapted for Lean and mathlib 4.30.0 in the Conjecture E project. -/
/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Johan Commelin, Mario Carneiro, Elias Judin
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public section
namespace MvPolynomial
variable {R S₁ S₂ : Type*} [CommSemiring R]
lemma sumAlgEquiv_X_inl (c : S₁) : sumAlgEquiv R S₁ S₂ (X <| .inl c) = X c := by simp
lemma sumAlgEquiv_X_inr (c : S₂) : sumAlgEquiv R S₁ S₂ (X <| .inr c) = C (X c) := by simp
end MvPolynomial
