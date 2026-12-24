/- Adapted for Lean and mathlib 4.30.0 in the Conjecture E project. -/
/-
Copyright (c) 2020 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau, Anne Baanen
-/
module

public import Mathlib.Algebra.Algebra.Tower

@[expose] public section
namespace AlgEquiv
variable (R : Type*) {S A : Type*} [CommSemiring R] [CommSemiring S] [Semiring A]
  [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A]

def restrictScalarsHom : (A ≃ₐ[S] A) →* (A ≃ₐ[R] A) where
  toFun := restrictScalars R
  map_mul' _ _ := rfl
  map_one' := rfl

@[simp]
theorem restrictScalarsHom_apply (f : A ≃ₐ[S] A) : f.restrictScalarsHom R = f.restrictScalars R :=
  rfl

theorem restrictScalarsHom_injective :
    Function.Injective (restrictScalarsHom R : (A ≃ₐ[S] A) →* (A ≃ₐ[R] A)) :=
  restrictScalars_injective R

end AlgEquiv
