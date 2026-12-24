/- Adapted for Lean and mathlib 4.30.0 in the Conjecture E project. -/
/-
Copyright (c) 2018 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau, Mario Carneiro, Johan Commelin, Amelia Livingston, Anne Baanen
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
@[expose] public section
namespace IsLocalization.Away
variable {R S P : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring P]
  [Algebra R S] (x : R) [Away x S]
variable {A : Type*} [CommSemiring A] [Algebra A R] [Algebra A S] [Algebra A P]
  [IsScalarTower A R S] {f : R →ₐ[A] P} (hf : IsUnit (f x))
include hf

/-- `AlgHom` version of `IsLocalization.Away.lift`. -/
noncomputable def liftAlgHom : S →ₐ[A] P where
  __ := lift x hf
  commutes' r := by simp [IsScalarTower.algebraMap_apply A R S]

theorem liftAlgHom_toRingHom : (liftAlgHom x hf : S →ₐ[A] P).toRingHom = lift x hf := rfl

@[simp]
theorem coe_liftAlgHom : ⇑(liftAlgHom x hf : S →ₐ[A] P) = lift x hf := rfl

theorem liftAlgHom_apply (s : S) : liftAlgHom x hf s = lift x hf s := rfl
end IsLocalization.Away
