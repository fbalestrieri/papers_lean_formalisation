import ConjectureE.ComparisonTheory.GenericAlgebraic

/-! # A common denominator for all generators of an affine chart -/

namespace ConjectureE.ComparisonTheory.Curves
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 950000
set_option maxRecDepth 3500

open Polynomial
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

open scoped nonZeroDivisors TensorProduct
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable [Algebra R A]
open Algebra.TensorProduct

theorem integral_after [Algebra R B] [Algebra R C] [Algebra B C] [IsScalarTower R B C]
    (f : A →ₐ[R] C) {x : A} {r : R} (h : IsIntegral R (r • x))
    (hr : IsUnit (algebraMap R B r)) : IsIntegral B (f x) := by
  have he : IsIntegral B ((algebraMap R B r) • f x) := by
    rw [IsScalarTower.algebraMap_smul,← map_smul]
    exact (h.map f).tower_top
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv'.mp hr
  have hx := he.smul b
  rw [← mul_smul,hb,one_smul] at hx
  exact hx

theorem finite_after [Algebra.FiniteType R A] [Algebra R B] (s : Finset A)
    (hs : Algebra.adjoin R (s : Set A) = ⊤)
    (h : ∀ a ∈ s, IsIntegral B ((includeRight : A →ₐ[R] B ⊗[R] A) a)) :
    Module.Finite B (B ⊗[R] A) := by
  let f : A →ₐ[R] B ⊗[R] A := includeRight
  have H (a : A) : IsIntegral B (f a) := by
    have e : a ∈ Algebra.adjoin R (s : Set A) := hs.symm ▸ Algebra.mem_top
    induction e using Algebra.adjoin_induction with
    | mem a ha => exact h a ha
    | algebraMap r =>
      rw [f.commutes,IsScalarTower.algebraMap_apply R B]
      exact isIntegral_algebraMap
    | add a b _ _ ha hb => rw [map_add]; exact ha.add hb
    | mul a b _ _ ha hb => rw [map_mul]; exact ha.mul hb

  apply Algebra.finite_iff_isIntegral_and_finiteType.mpr
  refine ⟨⟨fun x => ?_⟩,inferInstance⟩
  induction x using TensorProduct.induction_on with
  | zero => exact isIntegral_zero
  | add _ _ h h' => exact h.add h'
  | tmul b a =>
    have h := (H a).smul b
    change IsIntegral B (b • ((1 : B) ⊗ₜ[R] a)) at h
    simpa only [TensorProduct.smul_tmul',smul_eq_mul,mul_one] using h

theorem generic_finite [IsDomain R] [Algebra.FiniteType R A] [Algebra.IsAlgebraic R A] :
    ∃ r : R, r ≠ 0 ∧ ∀ (B : Type) [CommRing B] [Algebra R B], IsUnit (algebraMap R B r) →
      Module.Finite B (B ⊗[R] A) := by
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := R) (A := A)
  obtain ⟨r,hr,h⟩ := Algebra.IsAlgebraic.exists_integral_multiples R s
  exact ⟨r,hr,fun B _ _ hu => finite_after s hs (fun a ha =>
    integral_after (includeRight : A →ₐ[R] B ⊗[R] A) (h a ha) hu)⟩

end
end ConjectureE.ComparisonTheory.Curves
