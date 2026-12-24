import ConjectureE.GeometricCohomology.ProjectionSeparate
import ConjectureE.GeometricCohomology.MiracleFlat

/-! # Finite flat pointed projections avoiding the other branches -/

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

/-- Projection for local purity. A closed subset of dimension at most n
projects finitely to the horizontal n coordinates. The entire scheme
projects finitely and flatly to affine (n+1)-space. At the selected
point the map is étale, is an isomorphism on residues and has no other
point of the closed subset in its fibre. -/
theorem project [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k A]
    (m I : Ideal A) [m.IsMaximal] (v : Fin (n+1) → A)
    (hv : (evals v).toRingHom.Etale) (hd : ringKrullDim A ≤ ↑(n+1))
    (hI : ringKrullDim (A ⧸ I) ≤ n) :
    ∃ φ : Poly (n+1) →ₐ[k] A, φ.toRingHom.Finite ∧ φ.toRingHom.Flat ∧
      Distinguished I m φ ∧
      ((algebraMap A (Localization.AtPrime m)).comp φ.toRingHom).FormallyEtale ∧
      ((Ideal.Quotient.mkₐ k I).comp (φ.comp (MvPolynomial.rename Fin.succ))).toRingHom.Finite := by
  letI := Ideal.Quotient.field m
  haveI := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let q := Ideal.Quotient.mkₐ k I
  obtain ⟨x, f, hfin, hu, hf⟩ := preliminary (k := k) m I (v ∘ Fin.succ) hd hI
  let u := evals f
  obtain ⟨s, hs, hm, hsM⟩ := finite_fibre q (Ideal.Quotient.mkₐ_surjective k I) u hu m
  obtain ⟨g, P, hgfin, hg, hgen, hP, hsep⟩ := finite_separating m s hs hm x (v 0) f hfin
  let w : Fin (n+1) → A := Fin.cons g f
  let φ := evals w
  have hX : φ (MvPolynomial.X 0) = g := by simp [φ, w]
  have hr : φ.comp (MvPolynomial.rename Fin.succ) = u := by
    ext i
    simp [φ, u, w]
  have hw : ∀ i, Stationary k m (w i - v i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact hg
    | succ i =>
      refine ⟨X, separable_X, ?_⟩
      simpa [w] using hf i
  refine ⟨φ, hgfin, Parameters.finite_flat_etale φ (evals v) hgfin hv, ?_,
    etale_at_coordinates v w hv m hw, by rw [hr]; exact hu⟩
  refine ⟨(RingHom.Finite.of_surjective _ (Ideal.Quotient.mkₐ_surjective k I)).comp hgfin,
    ?_, ?_⟩
  · intro a
    obtain ⟨p, hp⟩ := hgen a
    refine ⟨aeval (MvPolynomial.X 0) p, ?_⟩
    rw [← aeval_algHom_apply, AlgHom.comp_apply, hX]
    exact hp
  · intro M hM hi he
    have hc : M.comap u = m.comap u := by
      rw [← hr]
      exact congrArg (Ideal.comap (MvPolynomial.rename Fin.succ)) he
    have hqI : RingHom.ker q = I := Ideal.Quotient.mkₐ_ker k I
    apply hsep M (hsM M hM (hqI.symm ▸ hi) hc)
    have hpg : φ (aeval (MvPolynomial.X 0) P) = aeval g P := by
      rw [← aeval_algHom_apply, hX]
    rw [← hpg] at hP ⊢
    change aeval (MvPolynomial.X 0) P ∈ M.comap φ
    rw [show M.comap φ = m.comap φ from he]
    exact hP

end
end ConjectureE.GeometricCohomology.FiniteProjection
