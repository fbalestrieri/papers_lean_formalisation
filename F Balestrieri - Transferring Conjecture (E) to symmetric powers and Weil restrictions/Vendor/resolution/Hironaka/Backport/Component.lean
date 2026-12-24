/- Adapted for Lean and mathlib 4.30.0 in the Conjecture E project. -/
module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public section
namespace MvPolynomial
theorem homogeneousComponent_eq_self {σ R : Type*} [CommSemiring R] {n : ℕ} {p : MvPolynomial σ R}
    (h : p.IsHomogeneous n) : homogeneousComponent n p = p :=
  (homogeneousComponent_of_mem h).trans (if_pos rfl)
end MvPolynomial
