import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Flat.Basic

/-! # Detecting tensors by finite field extensions -/

open Filter Polynomial
open scoped TensorProduct nonZeroDivisors
namespace ConjectureE.Ultra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {F A L : Type} [Field F] [CommRing A] [Algebra F A] [CommRing L] [Algebra F L]

theorem avoid_in_finite (F A : Type) [Field F] [CommRing A] [Algebra F A] [Algebra.FiniteType F A]
    [IsDomain A] {a : A} (ha : a ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (_ : Module.Finite F K)
      (g : A →ₐ[F] K), g a ≠ 0 := by
  haveI : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := F)
  have h : ∃ I : Ideal A, I.IsMaximal ∧ a ∉ I := by
    by_contra! h
    have e : a ∈ (⊥ : Ideal A).jacobson := Ideal.mem_sInf.mpr fun I he => h I he.2
    rw [← Ideal.radical_eq_jacobson,Ideal.IsPrime.radical (inferInstance : (⊥ : Ideal A).IsPrime),
      Ideal.mem_bot] at e
    exact ha e
  obtain ⟨I,_,hi⟩ := h
  letI := Ideal.Quotient.field I
  exact ⟨_,inferInstance,inferInstance,finite_of_finite_type_of_isJacobsonRing F (A ⧸ I),
    Ideal.Quotient.mkₐ F I,mt Ideal.Quotient.eq_zero_iff_mem.mp hi⟩

theorem detect {z : L ⊗[F] A} (hz : z ≠ 0) :
    ∃ a : A, a ≠ 0 ∧ ∀ {K : Type} [CommRing K] [Algebra F K] (g : A →ₐ[F] K), g a ≠ 0 →
      Algebra.TensorProduct.map (AlgHom.id F L) g z ≠ 0 := by
  classical
  let b := Module.Free.chooseBasis F L
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := A) b
  have H : ∃ i, e z i ≠ 0 := by
    by_contra! h
    exact hz (e.injective (by rw [map_zero]; exact Finsupp.ext h))
  obtain ⟨i,hi⟩ := H
  refine ⟨_,hi,?_⟩
  intro K _ _ g h he
  let d := TensorProduct.equivFinsuppOfBasisLeft (N := K) b
  have heq (t : L ⊗[F] A) : g (e t i) = d (Algebra.TensorProduct.map (AlgHom.id F L) g t) i := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]
    | tmul x y =>
      dsimp only [d,e]
      rw [Algebra.TensorProduct.map_tmul,AlgHom.id_apply,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,map_smul]
  apply h
  rw [heq,he,map_zero]
  rfl

def FiniteDomains (F L : Type) [Field F] [CommRing L] [Algebra F L] :=
  ∀ (K : Type) [Field K] [Algebra F K] [Module.Finite F K], IsDomain (L ⊗[F] K)

theorem tensor_mul_ne [IsDomain A] [Algebra.FiniteType F A] (h : FiniteDomains F L)
    {z w : L ⊗[F] A} (hz : z ≠ 0) (hw : w ≠ 0) : z * w ≠ 0 := by
  obtain ⟨a,ha,da⟩ := detect hz
  obtain ⟨b,hb,db⟩ := detect hw
  obtain ⟨K,_,_,_,g,hg⟩ := avoid_in_finite F A (mul_ne_zero ha hb)
  rw [map_mul,mul_ne_zero_iff] at hg
  haveI := h K
  intro he
  have H := congrArg (Algebra.TensorProduct.map (AlgHom.id F L) g) he
  rw [map_zero,map_mul] at H
  exact mul_ne_zero (da g hg.1) (db g hg.2) H

theorem finite_coefficients (z : L ⊗[F] A) :
    ∃ t : Finset A, ∀ B : Subalgebra F A, (↑t : Set A) ⊆ B →
      z ∈ (Algebra.TensorProduct.map (AlgHom.id F L) B.val).range := by
  classical
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨∅,fun _ _ => zero_mem _⟩
  | tmul a b =>
    refine ⟨{b},fun B h => ⟨a ⊗ₜ[F] (⟨b,h (by simp)⟩ : B),?_⟩⟩
    rw [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,Algebra.TensorProduct.map_tmul]
    rfl
  | add z w hz hw =>
    obtain ⟨s,hs⟩ := hz
    obtain ⟨t,ht⟩ := hw
    refine ⟨s ∪ t,fun B h => add_mem (hs B ?_) (ht B ?_)⟩
    · exact fun a ha => h (Finset.mem_union.mpr (.inl ha))
    · exact fun a ha => h (Finset.mem_union.mpr (.inr ha))

theorem domain_of_finite_domains (F L A : Type) [Field F] [CommRing L] [Algebra F L]
    [Nontrivial L] [CommRing A] [Algebra F A] [IsDomain A] (h : FiniteDomains F L) :
    IsDomain (L ⊗[F] A) := by
  classical
  haveI : NoZeroDivisors (L ⊗[F] A) := by
    constructor
    intro x y he
    by_contra! hne
    obtain ⟨s,hs⟩ := finite_coefficients x
    obtain ⟨t,ht⟩ := finite_coefficients y
    let B := Algebra.adjoin F (↑(s ∪ t) : Set A)
    haveI : Algebra.FiniteType F B := Algebra.FiniteType.adjoin_of_finite (Finset.finite_toSet _)
    obtain ⟨z,rfl⟩ := hs B (fun _ ha => Algebra.subset_adjoin (Finset.mem_union.mpr (.inl ha)))
    obtain ⟨w,rfl⟩ := ht B (fun _ ha => Algebra.subset_adjoin (Finset.mem_union.mpr (.inr ha)))
    have hj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id F L) B.val) :=
      TensorProduct.map_injective_of_flat_flat (LinearMap.id : L →ₗ[F] L) B.val.toLinearMap
        Function.injective_id Subtype.val_injective
    rw [← map_mul] at he
    exact tensor_mul_ne h ((map_ne_zero_iff _ hj).mp hne.1) ((map_ne_zero_iff _ hj).mp hne.2)
      (hj (he.trans (map_zero _).symm))
  have hi : Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[F] L ⊗[F] A) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap F L).injective
  haveI : Nontrivial (L ⊗[F] A) := hi.nontrivial
  exact NoZeroDivisors.to_isDomain _

end
end ConjectureE.Ultra
