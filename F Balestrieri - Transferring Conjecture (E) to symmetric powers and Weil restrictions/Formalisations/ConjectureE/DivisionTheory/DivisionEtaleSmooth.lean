import ConjectureE.DivisionTheory.DivisionEtaleFixed
import ConjectureE.GeometricCohomology.Restriction.LocalEtale
import ConjectureE.DivisionTheory.DivisionEtaleBranch

/-! # Purity at smooth points over a field of characteristic zero -/

namespace ConjectureE.DivisionTheory.Division
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

open scoped nonZeroDivisors TensorProduct KaehlerDifferential
open IsLocalRing
variable {k K L : Type} [Field k] [Field K] [Field L]
    {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

open GeometricCohomology.Lefschetz ComparisonTheory.Branch IntermediateField
variable [CharZero k] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]

theorem smooth_stable [Algebra.Smooth k R] {J : Ideal R} (h : Stable k J)
    (hne : J ≠ ⊥) : J = ⊤ := by
  by_contra ht
  obtain ⟨m,hm,hl⟩ := Ideal.exists_le_maximal _ ht
  obtain ⟨x,hx,n,_,_,_⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := m)
  have he := powers_le_nonZeroDivisors_of_noZeroDivisors
    (show x ≠ 0 from fun e => hx (by rw [e];exact Ideal.zero_mem _))
  let T := Localization.Away x
  haveI := IsLocalization.isDomain_of_le_nonZeroDivisors T he
  have hi := IsLocalization.injective T he
  have htop := etale_stable (ι := Fin n) (h.localization x hi)
    (mt (Ideal.map_eq_bot_iff_of_injective hi).mp hne)
  have H : (m.map (algebraMap R T)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (.powers x) _ _ inferInstance
      ((Ideal.disjoint_powers_iff_notMem_of_isPrime _).mpr hx)
  exact H.ne_top (top_unique (htop.ge.trans (Ideal.map_mono hl)))

theorem etale_over_smooth [Algebra.Smooth k R] [IsDomain S] [Algebra R S]
    [Module.Finite R S] [FaithfulSMul R S]
    (h : ExtendsDerivations k (algebraMap R S)) : Algebra.Etale R S := by
  haveI := Algebra.FiniteType.isNoetherianRing k R
  haveI := Algebra.charZero_of_charZero k R
  have hp := smooth_stable (stable_projective h) projective_nonzero
  have hu := smooth_stable (stable_unramified h) unramified_nonzero
  haveI : IsLocalization.Away (1 : R) R := by
    rw [IsLocalization.Away,Submonoid.powers_one]
    exact IsLocalization.self bot_le
  haveI : IsLocalization.Away (algebraMap R S 1) S := by
    rw [map_one,IsLocalization.Away,Submonoid.powers_one]
    exact IsLocalization.self bot_le
  exact (finite_etale_local (T := R) (B := S) (m := 1) (n := 1) (1 : R)
    (by rw [hp];trivial) (by rw [hu];trivial)).2

/-- Suppose the base is smooth and normal. If each
height-one inertia group of the splitting field fixes a subextension,
its entire normalization over the base is étale. -/
theorem etale_smooth (k : Type) [Field k] [CharZero k]
    (R : Type) [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [IsIntegrallyClosed R] (K B : Type) [Field K] [Field B]
    [Algebra R K] [IsFractionRing R K] [Algebra K B] [FiniteDimensional K B]
    [IsGalois K B] [Algebra R B] [IsScalarTower R K B]
    [Algebra.Smooth k R]
    (H : Subgroup (Gal(B/K))) (h : ∀ (q : Ideal (integralClosure R B)) [q.IsPrime],
      q.height = 1 → ∀ σ : Gal(B/K),
        (∀ x : integralClosure R B, actClosure R σ x - x ∈ q) → σ ∈ H) :
    Algebra.Etale R (integralClosure R (fixedField H)) := by
  haveI := CurveMap.finite_integralClosure k R K (fixedField H)
  haveI : FaithfulSMul R (fixedField H) := (faithfulSMul_iff_algebraMap_injective ..).mpr (by
    rw [IsScalarTower.algebraMap_eq R K (fixedField H)]
    exact (algebraMap K (fixedField H)).injective.comp (IsFractionRing.injective R K))
  exact etale_over_smooth (lifts_from_fixed (k := k) H h)

end
end ConjectureE.DivisionTheory.Division
