import ConjectureE.LocalPoints.RationalSpecialization
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! # Local points on geometrically integral affine curves -/

open Filter Polynomial
open scoped nonZeroDivisors TensorProduct
namespace ConjectureE.LocalPoints
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

theorem curve_normalization (A : Type) [CommRing A] [IsDomain A]
    [Algebra ℚ A] [Algebra.FiniteType ℚ A] (dim : ringKrullDim A ≤ 1) :
    Module.Finite ℚ A ∨ ∃ f : ℚ[X] →+* A, Function.Injective f ∧ f.Finite := by
  obtain ⟨n,g,hg,fg⟩ := exists_finite_inj_algHom_of_fg ℚ A
  have hn : n ≤ 1 := by
    let B := MvPolynomial (Fin n) ℚ
    letI : Algebra B A := g.toRingHom.toAlgebra
    haveI : Module.Finite B A := fg
    have ha : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr (by simpa using dim)
    have h : Ring.KrullDimLE 1 B := by
      refine Ring.KrullDimLE.mk₁' fun P hp _ => ?_
      obtain ⟨Q,_,hQ,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal A)
        (by rw [Ideal.comap_bot_of_injective (algebraMap B A) hg]; exact bot_le)
      have ne : Q ≠ ⊥ := by
        rintro rfl
        rw [Ideal.comap_bot_of_injective (algebraMap B A) hg] at he
        exact hp he.symm
      haveI := Ring.krullDimLE_one_iff_of_noZeroDivisors.mp ha Q ne hQ
      rw [← he]
      exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q
    have H := Ring.krullDimLE_iff.mp h
    dsimp only [B] at H
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field,zero_add,Nat.card_fin] at H
    exact_mod_cast H
  have hfg : g.toRingHom.Finite := fg
  interval_cases n
  · left
    let e := (MvPolynomial.isEmptyAlgEquiv ℚ (Fin 0)).symm
    rw [← RingHom.finite_algebraMap, RingHom.ext_rat (algebraMap ℚ A)
      (g.toRingHom.comp e.toRingHom)]
    exact hfg.comp (RingHom.Finite.of_surjective _ e.surjective)
  · right
    let e := (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).symm
    exact ⟨g.toRingHom.comp e.toRingHom,hg.comp e.injective,
      hfg.comp (RingHom.Finite.of_surjective _ e.surjective)⟩

/-- Weak Lang–Weil with lifting, for affine curves over ℚ. -/
theorem affine_curve (A : Type) [CommRing A] [IsDomain A]
    [Algebra ℚ A] [Algebra.FiniteType ℚ A]
    [IsDomain (AlgebraicClosure ℚ ⊗[ℚ] A)] (dim : ringKrullDim A ≤ 1) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Nonempty (A →+* ℚ_[p]) := by
  haveI := charZero_of_injective_algebraMap (algebraMap ℚ A).injective
  let L := FractionRing A
  have h : Plane.GroundConstants L := ground_constants A (AlgebraicClosure ℚ)
  rcases curve_normalization A dim with hfin | ⟨f,hf,fin⟩
  · let ι : A →ₐ[ℚ] L := ⟨algebraMap A L,RingHom.map_rat_algebraMap _⟩
    obtain ⟨g⟩ := ring_factor (algebraMap ℚ L) (algebraMap ℚ L).injective ι.toRingHom
      (fun a => h _ ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).algHom ι))
    exact Eventually.of_forall fun p _ => ⟨(algebraMap ℚ ℚ_[p]).comp g⟩
  · letI := f.toAlgebra
    haveI : FaithfulSMul ℚ[X] A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hf
    haveI : Module.Finite ℚ[X] A := fin
    exact affine_line_finite A L h

end
end ConjectureE.LocalPoints
