import ConjectureE.Projection.FiniteJets

/-! # Finiteness over all but one coordinate of a finite map -/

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

/-- If the finite map satisfies a monic equation in its vertical
coordinate, its projection to the remaining coordinates is integral. -/
theorem integral_tail (f : R[X] →+* A) (hf : f.Finite) {P : R[X]}
    (hu : IsUnit P.leadingCoeff) (hp : f P = 0) : (f.comp C).IsIntegral := by
  let I := RingHom.ker f
  let g := Ideal.Quotient.lift I f (fun _ h => h)
  have hg : g.Finite := RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk I) hf
  let j := (Ideal.Quotient.mk I).comp C
  have hj : j.IsIntegral :=
    (monic_of_isUnit_leadingCoeff_inv_smul hu).quotient_isIntegral (I := I)
      (Submodule.smul_of_tower_mem _ hu.unit⁻¹.val (show P ∈ I from hp))
  exact hj.trans j g (RingHom.finite_iff_isIntegral_and_finiteType.mp hg).1

theorem finite_tail [Algebra.FiniteType k A] {f : (Poly n)[X] →+* A}
    (hf : f.Finite) {P : (Poly n)[X]} (hu : IsUnit P.leadingCoeff)
    (hp : f P = 0) {g : Poly n →ₐ[k] A} (hg : g.toRingHom = f.comp C) :
    g.toRingHom.Finite := by
  rw [RingHom.finite_iff_isIntegral_and_finiteType]
  refine ⟨hg.symm ▸ integral_tail f hf hu hp, ?_⟩
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap k (Poly n))
  rw [show g.toRingHom.comp (algebraMap k (Poly n)) = algebraMap k A from
    RingHom.ext fun c => g.commutes c]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

theorem dependence (u : Poly (n+1) →ₐ[k] A) (hu : u.toRingHom.Finite)
    (hd : ringKrullDim A ≤ n) : ∃ P : Poly (n+1), P ≠ 0 ∧ u P = 0 := by
  by_contra! h
  have hi : Function.Injective u.toRingHom := by
    refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
    exact by_contradiction fun e => h a e ha
  have e := ConjectureEGeometry.PrincipalBaseChange.ringKrullDim_of_integral_injective
    u.toRingHom hi (RingHom.finite_iff_isIntegral_and_finiteType.mp hu).1
  rw [e, MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_fin] at hd
  exact Nat.not_succ_le_self n (by exact_mod_cast hd)

end
end ConjectureE.GeometricCohomology.FiniteProjection
