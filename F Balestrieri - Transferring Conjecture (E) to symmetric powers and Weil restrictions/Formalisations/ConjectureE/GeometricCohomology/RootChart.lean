import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-! # The integral cyclic root chart -/

open scoped nonZeroDivisors
namespace ConjectureE.GeometricCohomology.Ramification
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 820000
set_option maxRecDepth 3500

variable {k K F L E M : Type} [Field k] [Field K] [Field F] [Field L] [Field E] [Field M]
    {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

open Polynomial
variable {s : A} {n : ℕ}

abbrev cover (s : A) (n : ℕ) := AdjoinRoot (X^n - C s)
abbrev coordinate (s : A) (n : ℕ) : cover s n := AdjoinRoot.root _

theorem power_coordinate (s : A) (n : ℕ) :
    coordinate s n ^ n = algebraMap A (cover s n) s := by
  have H := AdjoinRoot.eval₂_root (X^n - C s)
  rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero] at H
  exact H

end
end ConjectureE.GeometricCohomology.Ramification
