import ConjectureE.Gabber.CartesianExtension
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-! # Cartesian modules on affine pullbacks -/

namespace ConjectureE.Gabber
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open Module
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι J : Type}

open scoped TensorProduct

variable {A B : Type} [CommRing A] [CommRing B]
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

theorem Cartesian.injective [Module R M] [Module S N] {σ : R →+* S} {f : M → N}
    (h : Cartesian σ f) (hs : σ.FaithfullyFlat) : Function.Injective f := by
  letI := σ.toAlgebra
  letI := Module.compHom N σ
  haveI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI : Module.FaithfullyFlat R S := RingHom.faithfullyFlat_algebraMap_iff.mp hs
  exact Coaction.injective h.base

section
variable [Algebra R S] [Algebra R A] [Algebra R B]
    [Algebra S B] [Algebra A B] [IsScalarTower R S B] [IsScalarTower R A B]
    [Module R M] [Module A M] [IsScalarTower R A M]
    [Module B N] [Module S N] [IsScalarTower S B N]

theorem Cartesian.pushout_equiv [Algebra.IsPushout R S A B] {f : M → N}
    (h : Cartesian (algebraMap A B) f) :
    ∃ e : (S ⊗[R] M) ≃ₗ[S] N, ∀ s m, e (s ⊗ₜ[R] m) = algebraMap S B s • f m := by
  letI := Module.compHom N (algebraMap A B)
  haveI : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let i : M →ₗ[A] N := h.lin.linear
  have hi : IsBaseChange B i := (compare rfl i).mp h
  let e := (Algebra.IsPushout.cancelBaseChange R S A B M).symm.trans (hi.equiv.restrictScalars S)
  refine ⟨e,fun s m => ?_⟩
  rw [show e = (Algebra.IsPushout.cancelBaseChange R S A B M).symm.trans
      (hi.equiv.restrictScalars S) from rfl,LinearEquiv.trans_apply,LinearEquiv.restrictScalars_apply,
    Algebra.IsPushout.cancelBaseChange_symm_tmul,hi.equiv_tmul]
  rfl

end

attribute [local instance] Algebra.TensorProduct.rightAlgebra

open Algebra.TensorProduct

variable [Algebra R S] [Algebra R A] [Module R M] [Module A M] [IsScalarTower R A M]
    [Module (S ⊗[R] A) N] [Module S N] [IsScalarTower S (S ⊗[R] A) N]

theorem Cartesian.tensor_equiv {f : M → N}
    (h : Cartesian (includeRight : A →ₐ[R] S ⊗[R] A).toRingHom f) :
    ∃ e : (S ⊗[R] M) ≃ₗ[S] N, ∀ s m, e (s ⊗ₜ[R] m) = (s ⊗ₜ[R] (1 : A)) • f m :=
  Cartesian.pushout_equiv (R := R) (S := S) (A := A) (B := S ⊗[R] A) h

end
end ConjectureE.Gabber
