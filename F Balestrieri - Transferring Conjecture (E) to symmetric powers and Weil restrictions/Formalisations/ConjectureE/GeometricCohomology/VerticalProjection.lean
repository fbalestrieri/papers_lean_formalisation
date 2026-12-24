import ConjectureE.GeometricCohomology.FlatProjection

/-! # Avoiding a closed subset on a vertical line -/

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

/-- A nonzero leading coefficient which stays a unit in the fibre
allows a section avoiding the zero set. -/
theorem avoids (k : Type) [Field k] [Infinite k] [Algebra k R]
    (p : Ideal R) [p.IsPrime] {P : R[X]} (hP : P.Monic) :
    ∃ c : R, P.eval c ∉ p := by
  let q := Ideal.Quotient.mk p
  haveI : Infinite (R ⧸ p) := Infinite.of_injective _ (algebraMap k (R ⧸ p)).injective
  by_contra! h
  apply (hP.map q).ne_zero
  apply Polynomial.funext
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [eval_zero, eval_map, eval₂_at_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (h y)

theorem monic_relation (φ : R[X] →+* A) (I : Ideal A)
    (hu : (((Ideal.Quotient.mk I).comp φ).comp C).Finite) :
    ∃ P : R[X], P.Monic ∧ φ P ∈ I := by
  let q := (Ideal.Quotient.mk I).comp φ
  obtain ⟨P, hm, he⟩ := (RingHom.finite_iff_isIntegral_and_finiteType.mp hu).1 (q X)
  refine ⟨P, hm, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change q P = 0
  rw [← hom_eval₂, eval₂_C_X] at he
  exact he

theorem formal_bijective (φ : R →+* S) (h : Function.Bijective φ) :
    φ.FormallyEtale := by
  letI := φ.toAlgebra
  haveI : Algebra.Etale R S := RingHom.Etale.of_bijective h
  exact inferInstanceAs (Algebra.FormallyEtale R S)

/-- Keep the vertical coordinate as a polynomial variable. The closed
set is contained in the simultaneous vanishing of a nonzero horizontal
polynomial and a monic polynomial in the vertical coordinate. -/
theorem vertical [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k A]
    (m I : Ideal A) [m.IsMaximal] (v : Fin (n+1+1) → A)
    (hv : (evals v).toRingHom.Etale) (hd : ringKrullDim A ≤ ↑(n+1+1))
    (hI : ringKrullDim (A ⧸ I) ≤ n) :
    ∃ (φ : (Poly (n+1))[X] →+* A) (d : Poly (n+1)) (P : (Poly (n+1))[X]),
      φ.Finite ∧ φ.Flat ∧
      (∀ M : Ideal A, M.IsPrime → I ≤ M → M.comap φ = m.comap φ → M = m) ∧
      Function.Surjective ((Ideal.Quotient.mk m).comp φ) ∧
      ((algebraMap A (Localization.AtPrime m)).comp φ).FormallyEtale ∧
      d ≠ 0 ∧ φ (C d) ∈ I ∧ P.Monic ∧ φ P ∈ I := by
  obtain ⟨f, hf, hfl, hj, he, hfin⟩ := project (k := k) m I v hv hd
    (hI.trans (by exact_mod_cast Nat.le_succ n))
  let e := (MvPolynomial.finSuccEquiv k (n+1)).symm
  let φ := f.toRingHom.comp e.toRingHom
  have hC : e.toAlgHom.comp (CAlgHom (R := k) (A := Poly (n+1))) =
      MvPolynomial.rename Fin.succ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, CAlgHom_apply, ← MvPolynomial.finSuccEquiv_X_succ,
      MvPolynomial.rename_X]
    exact AlgEquiv.symm_apply_apply _ _
  let g := (Ideal.Quotient.mkₐ k I).comp (f.comp (MvPolynomial.rename Fin.succ))
  have hg : g.toRingHom = ((Ideal.Quotient.mk I).comp φ).comp C := by
    unfold g
    rw [← hC]
    rfl
  obtain ⟨d, hne, hd⟩ := dependence g hfin hI
  obtain ⟨P, hm, hP⟩ := monic_relation φ I (hg ▸ show g.toRingHom.Finite from hfin)
  refine ⟨φ, d, P, hf.comp (RingHom.Finite.of_surjective _ e.surjective),
    (RingHom.Flat.of_bijective e.bijective).comp hfl, ?_, ?_,
    (formal_bijective e.toRingHom e.bijective).comp he, hne,
    Ideal.Quotient.eq_zero_iff_mem.mp ?_, hm, hP⟩
  · intro M hM hi eq
    apply hj.single M hM hi
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    exact show y ∈ M.comap φ ↔ y ∈ m.comap φ by rw [eq]
  · exact hj.residue.comp e.surjective
  · change (((Ideal.Quotient.mk I).comp φ).comp C) d = 0
    rw [← hg]
    exact hd

end
end ConjectureE.GeometricCohomology.FiniteProjection
