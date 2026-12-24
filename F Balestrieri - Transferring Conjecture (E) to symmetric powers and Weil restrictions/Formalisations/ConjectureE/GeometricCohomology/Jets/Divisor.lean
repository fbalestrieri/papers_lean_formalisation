import ConjectureE.GeometricCohomology.Jets.Frame
import ConjectureE.Projection.FiniteJets

/-! # Algebraic dependence on a proper closed subset of a finite-type domain -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open MvPolynomial
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] {A B R : Type}
  [CommRing A] [CommRing B] [CommRing R] {ι : Type} {n m d r : ℕ}

open Cardinal AlgebraicIndependent
open scoped nonZeroDivisors

variable [Algebra k A]

theorem normalization_trdeg (g : MvPolynomial ι k →ₐ[k] A)
    (hg : Function.Injective g) (hf : g.toRingHom.Finite) [IsDomain A] :
    Algebra.trdeg k A = #ι := by
  let R := MvPolynomial ι k
  let x : ι → A := g ∘ X
  have he : aeval (R := k) x = g := (MvPolynomial.aeval_unique g).symm
  have hi : AlgebraicIndependent k x := by rwa [algebraicIndependent_iff_injective_aeval,he]
  have hb : IsTranscendenceBasis k x := by
    rw [hi.isTranscendenceBasis_iff_isAlgebraic,← aeval_range,he]
    letI : Algebra R A := g.toAlgebra
    letI : Algebra R g.range := g.rangeRestrict.toAlgebra
    haveI : IsScalarTower R g.range A := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : Module.Finite R A := hf
    exact Algebra.isAlgebraic_def.mpr fun a => ((Algebra.IsIntegral.isIntegral (R := R) a).tower_top
      (A := g.range)).isAlgebraic
  exact hb.cardinalMk_eq_trdeg.symm

theorem dimension_trdeg (k A : Type) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (hd : ringKrullDim A = ↑n) :
    Algebra.trdeg k A = ↑n := by
  obtain ⟨m,g,hg,fg⟩ := exists_finite_inj_algHom_of_fg k A
  have H := ConjectureEGeometry.PrincipalBaseChange.ringKrullDim_of_integral_injective
    g.toRingHom hg (RingHom.finite_iff_isIntegral_and_finiteType.mp fg).1
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field,
    zero_add,Nat.card_fin,hd] at H
  have hm : n = m := by exact_mod_cast H
  rw [normalization_trdeg g hg fg,hm]
  simp

theorem divisor_relation [IsDomain A] [Algebra.FiniteType k A] [Finite ι]
    (x : ι → A) (hd : ringKrullDim A = ↑(Nat.card ι)) {b : A} (hb : b ≠ 0) :
    ∃ p : MvPolynomial ι k, p ≠ 0 ∧ b ∣ aeval x p := by
  by_cases hx : AlgebraicIndependent k x
  · have ht : Algebra.trdeg k A ≤ #ι := by
      rw [dimension_trdeg k A hd,Nat.card,Cardinal.cast_toNat_of_lt_aleph0 (lt_aleph0_of_finite ι)]
    haveI := hx.isTranscendenceBasis_iff_isAlgebraic.mp
      (hx.isTranscendenceBasis_of_trdeg_le_of_finite ht)
    obtain ⟨a,ha,hba⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin k (Set.range x)) b).exists_nonzero_dvd
       (mem_nonZeroDivisors_of_ne_zero hb)
    obtain ⟨p,hp⟩ : a.val ∈ (aeval (R := k) x).range := by rw [aeval_range]; exact a.property
    change aeval x p = a.val at hp
    refine ⟨p,?_,?_⟩
    · intro he
      apply ha
      apply Subtype.ext
      exact hp.symm.trans (by rw [he,map_zero];rfl)
    · rw [hp]
      exact hba
  · rw [algebraicIndependent_iff_injective_aeval,injective_iff_map_eq_zero] at hx
    push Not at hx
    obtain ⟨p,hp,hne⟩ := hx
    exact ⟨p,hne,hp.symm ▸ dvd_zero _⟩

end
end ConjectureE.GeometricCohomology.Jet
