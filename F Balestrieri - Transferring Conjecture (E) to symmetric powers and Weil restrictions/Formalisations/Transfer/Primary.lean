import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Torsion supported on a finite set of primes -/

namespace ConjectureE.Transfer

/-- For a finite set of primes, the subgroup denoted by M{P} in §1.2.
The empty product is 1, so only zero passes the test for the empty set. -/
def Primary (P : Finset ℕ) {A : Type*} [AddCommGroup A] (x : A) : Prop :=
  ∃ r : ℕ, (P.prod id) ^ r • x = 0

end ConjectureE.Transfer
