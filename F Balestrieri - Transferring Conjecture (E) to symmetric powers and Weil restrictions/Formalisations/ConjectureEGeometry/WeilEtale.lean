import ConjectureEGeometry.WeilPresentation
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! # Étaleness of affine Weil restriction

For a finite free algebra, scalar extension carries a square-zero surjection to
a square-zero surjection. Transporting the unique infinitesimal lift through the
representing bijection proves formal étaleness. The finite presentation of the Weil ring then gives étaleness.
-/

open AlgebraicGeometry
open scoped TensorProduct
namespace ConjectureEGeometry.WeilAffine
noncomputable section
universe u

variable {k K R S : Type u} [CommRing k] [CommRing K] [Algebra k K]
  [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  {ι : Type u} [Fintype ι] (b : Module.Basis ι k K)

include b in
theorem changeAlgebra_surjective (q : R →ₐ[k] S) (hq : Function.Surjective q) :
    Function.Surjective (changeAlgebra (K := K) q) := by
  intro y
  choose x hx using fun i => hq (coeff b y i)
  exact ⟨expand b x, coeff_ext b (fun i => by simp [hx])⟩

include b in
theorem changeAlgebra_squareZero (J : Ideal R) (hJ : J ^ 2 = ⊥) :
    (RingHom.ker (changeAlgebra (K := K) (Ideal.Quotient.mkₐ k J)).toRingHom) ^ 2 = ⊥ := by
  classical
  let q := changeAlgebra (K := K) (Ideal.Quotient.mkₐ k J)
  have hc (z : K ⊗[k] R) (hz : z ∈ RingHom.ker q.toRingHom) (i : ι) : coeff b z i ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (Ideal.Quotient.mkₐ k J) _ = 0
    rw [← coeff_changeAlgebra]
    change coeff b (q z) i = 0
    simp [show q z = 0 from hz, coeff]
  rw [pow_two, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  have hxy (i j : ι) : coeff b x i * coeff b y j = 0 := by
    have H := Ideal.mul_mem_mul (hc x hx i) (hc y hy j)
    rwa [← pow_two, hJ, Ideal.mem_bot] at H
  change x * y = 0
  conv_lhs => rw [← expand_coeff b x, ← expand_coeff b y]
  simp [expand, Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, hxy]

private theorem formallyEtale_comp_surjection
    {B C A : Type u} [CommRing B] [CommRing C] [CommRing A]
    [Algebra K B] [Algebra K C] [Algebra K A] [Algebra.FormallyEtale K A]
    (q : B →ₐ[K] C) (hq : Function.Surjective q) (hker : (RingHom.ker q.toRingHom) ^ 2 = ⊥) :
    Function.Bijective (q.comp : (A →ₐ[K] B) → (A →ₐ[K] C)) := by
  let J := RingHom.ker q.toRingHom
  let e : (B ⧸ J) ≃ₐ[K] C := Ideal.quotientKerAlgEquivOfSurjective hq
  let E : (A →ₐ[K] B ⧸ J) ≃ (A →ₐ[K] C) :=
    { toFun := fun g => e.toAlgHom.comp g
      invFun := fun g => e.symm.toAlgHom.comp g
      left_inv := fun _ => AlgHom.ext fun x => e.symm_apply_apply _
      right_inv := fun _ => AlgHom.ext fun x => e.apply_symm_apply _ }
  have He : E ∘ (Ideal.Quotient.mkₐ K J).comp = (q.comp : (A →ₐ[K] B) → _) :=
    funext fun _ => AlgHom.ext fun _ => Ideal.quotientKerAlgEquivOfSurjective_mk hq _
  exact He ▸ E.bijective.comp (Algebra.FormallyEtale.comp_bijective K A J hker)

variable (A : Type u) [CommRing A] [Algebra K A]

/-- Affine Weil restriction along a finite free ring map preserves formal étaleness. -/
instance formallyEtale_affineRing [Algebra.FormallyEtale K A] :
    Algebra.FormallyEtale k (affineRing b A) := by
  apply Algebra.FormallyEtale.iff_comp_bijective.mpr
  intro B _ _ J hJ
  let q := Ideal.Quotient.mkₐ k J
  have H := formallyEtale_comp_surjection (A := A) (changeAlgebra (K := K) q)
    (changeAlgebra_surjective b q (Ideal.Quotient.mk_surjective))
    (changeAlgebra_squareZero b J hJ)
  let e := affinePoints (R := B) b A
  let e' := affinePoints (R := B ⧸ J) b A
  have h : e'.symm ∘ (changeAlgebra (K := K) q).comp ∘ e = q.comp := by
    funext f
    apply e'.injective
    exact (e'.apply_symm_apply _).trans (affinePoints_natural b A f q).symm
  exact h ▸ e'.symm.bijective.comp (H.comp e.bijective)

/-- The affine restriction of an étale algebra along a finite free ring map is étale. -/
instance etale_affineRing [Algebra.Etale K A] :
    Algebra.Etale k (affineRing b A) where
  formallyEtale := formallyEtale_affineRing b A
  finitePresentation := finitePresentation_affineRing b A

end
end ConjectureEGeometry.WeilAffine
