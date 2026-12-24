import ConjectureE.Projection.PointedProjection

/-! # Finite projections preserving specified jets and values on a finite set -/

namespace ConjectureE.GeometricCohomology.FiniteProjection
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open Polynomial
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

open Projection
variable {k A D : Type} [Field k] [CommRing A] [CommRing D] [Algebra k A] [Algebra k D]
    {n : ℕ}

local notation "Poly" i:arg => MvPolynomial (Fin i) k
local notation "evals" => MvPolynomial.aeval (R := k)

variable [Algebra.FiniteType k A]

/-- A monic polynomial in the vertical coordinate that vanishes on a
given finite set of closed points. -/
theorem vertical_zero (s : Set (Ideal A)) (hs : s.Finite)
    (hm : ∀ M ∈ s, M.IsMaximal) (x : A) :
    ∃ P : k[X], P.Monic ∧ 0 < P.natDegree ∧ ∀ M ∈ s, aeval x P ∈ M := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨X, monic_X, by simp, by simp⟩
  | @insert M s _ hs ih =>
    obtain ⟨Q, hQ, hd, h⟩ := ih (fun J hJ => hm J (Set.mem_insert_of_mem _ hJ))
    haveI : M.IsMaximal := hm M (Set.mem_insert _ _)
    letI := Ideal.Quotient.field M
    haveI := finite_of_finite_type_of_isJacobsonRing k (A ⧸ M)
    let P := minpoly k (Ideal.Quotient.mk M x)
    have hP : P.Monic := minpoly.monic (IsIntegral.of_finite _ _)
    refine ⟨P * Q, hP.mul hQ, by rw [hP.natDegree_mul hQ]; omega, ?_⟩
    intro J hJ
    rw [map_mul]
    rcases hJ with rfl | hJ
    · apply J.mul_mem_right
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [← Ideal.Quotient.mkₐ_eq_mk k J, ← aeval_algHom_apply]
      exact minpoly.aeval _ _
    · exact J.mul_mem_left _ (h J hJ)

/-- Alter an arbitrary vertical coordinate by a function vanishing
to order at least two at all the chosen points, restoring finiteness. -/
theorem vertical_jets [Nontrivial A] (s : Set (Ideal A)) (hs : s.Finite)
    (hm : ∀ M ∈ s, M.IsMaximal) (x g : A) (v : Fin n → A)
    (h : (evals (Fin.cons x v)).toRingHom.Finite) :
    ∃ z : A, (evals (Fin.cons z v)).toRingHom.Finite ∧
      ∀ M ∈ s, z - g ∈ M ^ 2 := by
  obtain ⟨P, hP, hd, he⟩ := vertical_zero (k := k) s hs hm x
  let y := aeval x P
  have H := (finite_parameters _).mp h
  rw [Fin.range_cons] at H
  have hy : ∀ a : A, IsIntegral (Algebra.adjoin k (insert y (Set.range v))) a := by
    refine integral_replace H ?_
    rintro a (rfl | ha)
    · let B := Algebra.adjoin k (insert y (Set.range v))
      refine IsIntegral.of_aeval_monic (hP.map (algebraMap k B)) ?_ ?_
      · rw [hP.natDegree_map]
        exact hd.ne'
      rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq]
      exact integral_in (k := k) (s := insert y (Set.range v)) (Set.mem_insert _ _)
    · exact integral_in (Set.mem_insert_of_mem _ ha)
  obtain ⟨d, hlen, hi⟩ := integral_after_change y g (hy g)
  refine ⟨g - y ^ d, (finite_parameters _).mpr ?_, fun M hM => ?_⟩
  · rw [Fin.range_cons]
    refine integral_replace hy ?_
    rintro a (rfl | ha)
    · exact hi
    · exact integral_in (Set.mem_insert_of_mem _ ha)
  rw [sub_right_comm, sub_self, zero_sub]
  exact (M ^ 2 : Ideal A).neg_mem (Ideal.pow_le_pow_right hlen
    (Ideal.pow_mem_pow (he M hM) d))

end
end ConjectureE.GeometricCohomology.FiniteProjection
