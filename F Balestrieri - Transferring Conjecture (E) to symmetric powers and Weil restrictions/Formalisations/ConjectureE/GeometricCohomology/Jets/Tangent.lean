import ConjectureE.GeometricCohomology.Jets.Frame

/-! # A criterion for algebraic independence from a tangent space -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open MvPolynomial
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] {A B R : Type}
  [CommRing A] [CommRing B] [CommRing R] {ι : Type} {n m d r : ℕ}

variable [Algebra k A] [Fintype ι]

omit [Fintype ι] in
theorem euler_coefficient (p : MvPolynomial ι k) (i : ι) (m : ι →₀ ℕ) :
    coeff m (X i * pderiv i p) = (m i : k) * coeff m p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add,mul_add,coeff_add,hp,hq,coeff_add,mul_add]
  | monomial n c =>
    rw [X_mul_pderiv_monomial,coeff_smul,coeff_monomial]
    split_ifs with h
    · subst n
      simp
    · simp

omit [Fintype ι] in
theorem lower_relation {p : MvPolynomial ι k} {i : ι} (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  have H : (X i * pderiv i p).totalDegree ≤ p.totalDegree := by
    refine totalDegree_le_of_support_subset fun m hm => ?_
    rw [mem_support_iff,euler_coefficient] at hm
    exact mem_support_iff.mpr (mul_ne_zero_iff.mp hm).2
  rw [totalDegree_mul_of_isDomain (X_ne_zero _) h,totalDegree_X] at H
  omega

omit [Fintype ι] in
theorem constant_of_partials [CharZero k] (p : MvPolynomial ι k)
    (h : ∀ i, pderiv i p = 0) : p = C (coeff 0 p) := by
  classical
  ext m
  rw [coeff_C]
  split_ifs with hm
  · simp [hm]
  · have hh : ∃ i, m i ≠ 0 := by
      by_contra! h
      exact hm (Finsupp.ext h).symm
    obtain ⟨i,hi⟩ := hh
    have H := euler_coefficient p i m
    rw [h,mul_zero,coeff_zero,eq_comm,mul_eq_zero] at H
    exact H.resolve_left (Nat.cast_ne_zero.mpr hi)

end
end ConjectureE.GeometricCohomology.Jet
