import ConjectureE.Gabber.CartesianTensor

/-! # Scalar extension of equivalences along cartesian maps -/

namespace ConjectureE.Gabber
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open scoped TensorProduct
open TensorProduct.AlgebraTensorModule
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

namespace Cartesian
variable {M N P Q : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module S P] [AddCommGroup Q] [Module S Q]
    {σ : R →+* S} {f : M → P} {g : N → Q}

def transport (h : Cartesian σ f) (j : Cartesian σ g) (e : M ≃ₗ[R] N) : P ≃ₗ[S] Q :=
  letI := σ.toAlgebra
  h.equiv.symm.trans ((e.baseChange R S M N).trans j.equiv)

theorem transport_apply (h : Cartesian σ f) (j : Cartesian σ g) (e : M ≃ₗ[R] N) (x : M) :
    h.transport j e (f x) = g (e x) := by
  letI := σ.toAlgebra
  have he : h.equiv.symm (f x) = (1 : S) ⊗ₜ[R] x := by
    apply h.equiv.injective
    rw [LinearEquiv.apply_symm_apply,h.equiv_tmul,one_smul]
  rw [transport,LinearEquiv.trans_apply,he,LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul,j.equiv_tmul,one_smul]

end Cartesian

theorem LinearOver.post {M Q P : Type} [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module S Q] {σ : R →+* S} [AddCommGroup P] [Module S P]
    {f : M → Q} (hf : LinearOver σ f) (e : Q ≃ₗ[S] P) :
    LinearOver σ (e ∘ f) :=
  ⟨fun x y => by simp [hf.add],fun r x => by simp [hf.smul]⟩

theorem LinearOver.pre {M Q P : Type} [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module S Q] {σ : R →+* S} [AddCommGroup P] [Module R P]
    {f : M → Q} (hf : LinearOver σ f) (e : P ≃ₗ[R] M) :
    LinearOver σ (f ∘ e) :=
  ⟨fun x y => by simp [hf.add],fun r x => by simp [hf.smul]⟩

end
end ConjectureE.Gabber
