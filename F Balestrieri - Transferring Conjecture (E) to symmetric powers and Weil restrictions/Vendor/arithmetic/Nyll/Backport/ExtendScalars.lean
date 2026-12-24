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
variable {R S A : Type*} [CommSemiring R] [CommSemiring S] [Semiring A]
  [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A]

def extendScalarsHomOfSurjective (h : Function.Surjective (algebraMap R S)) :
    (A ≃ₐ[R] A) ≃* (A ≃ₐ[S] A) where
  toFun := extendScalarsOfSurjective h
  invFun := restrictScalars R
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

end AlgEquiv
