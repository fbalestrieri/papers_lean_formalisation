import ConjectureE.GeometricCohomology.Nagata
import ConjectureE.GeometricCohomology.ProjectionTail

/-! # A simultaneous projection of a variety and its proper closed subset -/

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

/-- The inverse Nagata change fixes the first coordinate and changes
the others only in degrees at least two in the first. -/
theorem shear (P : Poly (n+1)) (v : Fin (n+1) → A) :
    ∃ w : Fin (n+1) → A, evals w = (evals v).comp (Nagata.T P).symm.toAlgHom ∧
      w 0 = v 0 ∧ ∀ i : Fin n, ∃ d : ℕ, 2 ≤ d ∧ w i.succ = v i.succ - v 0 ^ d := by
  let f := (evals v).comp (Nagata.T P).symm.toAlgHom
  let w := f ∘ MvPolynomial.X
  refine ⟨w, (MvPolynomial.aeval_unique f).symm, ?_, ?_⟩
  · simp [w, f, Nagata.T, NoetherNormalization.T1]
  · intro i
    refine ⟨(2 + P.totalDegree) ^ i.succ.val,
      (show 2 ≤ 2 + P.totalDegree by omega).trans
        (Nat.le_self_pow (by simp) _), ?_⟩
    simp [w, f, Nagata.T, NoetherNormalization.T1, sub_eq_add_neg]

/-- Restrict to a hypersurface, then discard the vertical coordinate. -/
theorem finite_on_relation [Algebra.FiniteType k A] {u : Poly (n+1) →ₐ[k] A}
    (hu : u.toRingHom.Finite) {P : Poly (n+1)} (hne : P ≠ 0) (hp : u P = 0)
    {w : Fin (n+1) → A} (hw : evals w = u.comp (Nagata.T P).symm.toAlgHom) :
    (evals (w ∘ Fin.succ)).toRingHom.Finite := by
  let e := (Nagata.T P).trans (MvPolynomial.finSuccEquiv k n)
  let f := u.comp e.symm.toAlgHom
  have hf : f.toRingHom.Finite := hu.comp
    (RingHom.Finite.of_surjective _ e.symm.surjective)
  have he : f (e P) = 0 := by simp [f, hp]
  refine finite_tail hf (Nagata.T_leadingcoeff_isUnit P hne) he ?_
  have h : evals (w ∘ Fin.succ) =
      f.comp (CAlgHom (R := k) (A := Poly n)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [MvPolynomial.aeval_X, AlgHom.comp_apply, CAlgHom_apply,
      ← MvPolynomial.finSuccEquiv_X_succ]
    change w i.succ = u ((Nagata.T P).symm ((MvPolynomial.finSuccEquiv k n).symm _))
    rw [AlgEquiv.symm_apply_apply, ← AlgEquiv.coe_algHom, ← AlgHom.comp_apply,
      ← hw, MvPolynomial.aeval_X]
  exact congrArg AlgHom.toRingHom h

theorem simultaneous [Algebra.FiniteType k D] (q : A →ₐ[k] D) (hq : Function.Surjective q)
    (hd : ringKrullDim D ≤ n) (v : Fin (n+1) → A) (hv : (evals v).toRingHom.Finite)
    {m : Ideal A} (hm : v 0 ∈ m) :
    ∃ w : Fin (n+1) → A, (evals w).toRingHom.Finite ∧
      (q.comp (evals (w ∘ Fin.succ))).toRingHom.Finite ∧
      ∀ i : Fin n, w i.succ - v i.succ ∈ m ^ 2 := by
  let u := q.comp (evals v)
  have hu : u.toRingHom.Finite := (RingHom.Finite.of_surjective _ hq).comp hv
  obtain ⟨P, hP, hp⟩ := dependence u hu hd
  obtain ⟨w, hw, _, hjet⟩ := shear P v
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [hw]
    exact hv.comp (RingHom.Finite.of_surjective _ (Nagata.T P).symm.surjective)
  · rw [MvPolynomial.comp_aeval]
    refine finite_on_relation (w := q ∘ w) hu hP hp ?_
    have e : q.comp (evals w) = evals (q ∘ w) := MvPolynomial.comp_aeval w q
    rw [← e, hw, ← AlgHom.comp_assoc]
  · intro i
    obtain ⟨d, h, e⟩ := hjet i
    rw [e, sub_right_comm, sub_self, zero_sub]
    exact (m ^ 2 : Ideal A).neg_mem (Ideal.pow_le_pow_right h (Ideal.pow_mem_pow hm d))

end
end ConjectureE.GeometricCohomology.FiniteProjection
