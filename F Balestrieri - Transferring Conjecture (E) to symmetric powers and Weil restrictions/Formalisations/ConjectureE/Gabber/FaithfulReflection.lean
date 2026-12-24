import ConjectureE.Gabber.CartesianPushout

/-! # Reflection of cartesian maps by faithfully flat scalar extension -/

namespace ConjectureE.Gabber
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open TensorProduct
open scoped TensorProduct
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  [AddCommGroup P] [Module T P] {σ : R →+* S} {τ : S →+* T}

namespace Cartesian

theorem bijective {Q : Type} [AddCommGroup Q] [Module S Q]
    {g : N → P} (hg : Cartesian τ g) (ht : τ.FaithfullyFlat) (u : Q →ₗ[S] N)
    (h : Cartesian τ (g ∘ u)) : Function.Bijective u := by
  letI := τ.toAlgebra
  letI := Module.compHom P τ
  haveI : IsScalarTower S T P := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI : Module.FaithfullyFlat S T := RingHom.faithfullyFlat_algebraMap_iff.mp ht
  apply (Module.FaithfullyFlat.lTensor_bijective_iff_bijective S T u).mp
  have e : hg.base.equiv ∘ u.lTensor T = h.base.equiv := by
    funext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [Function.comp_apply,map_add] at *; rw [hx,hy]
    | tmul t q =>
      rw [Function.comp_apply,LinearMap.lTensor_tmul,IsBaseChange.equiv_tmul,
        IsBaseChange.equiv_tmul]
      rfl
  apply (Function.Bijective.of_comp_iff' hg.base.equiv.bijective _).mp
  rw [e]
  exact h.base.equiv.bijective

theorem tensor (R S M : Type) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] :
    Cartesian (algebraMap R S) (fun m : M => (1 : S) ⊗ₜ[R] m) :=
  of_base (u := TensorProduct.mk R S M 1)
    (IsBaseChange.of_equiv (.refl _ _) fun _ => rfl)

theorem reflect {f : M → N} {g : N → P} (hg : Cartesian τ g) (ht : τ.FaithfullyFlat)
    (hf : LinearOver σ f) (h : Cartesian (τ.comp σ) (g ∘ f)) : Cartesian σ f := by
  letI := σ.toAlgebra
  letI := Module.compHom N σ
  haveI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let u := LinearMap.liftBaseChange S hf.linear
  have he (m : M) : u ((1 : S) ⊗ₜ[R] m) = f m := by
    unfold u
    rw [LinearMap.liftBaseChange_tmul,one_smul]; rfl
  have hl : LinearOver τ (g ∘ u) :=
    ⟨fun a b => by simp [hg.lin.add],fun s a => by simp [hg.lin.smul]⟩
  have hu : Cartesian τ (g ∘ u) := by
    apply (tensor R S M).of_comp hl
    have e : (g ∘ u) ∘ (fun m : M => (1 : S) ⊗ₜ[R] m) = g ∘ f :=
      funext fun m => congrArg g (he m)
    rw [e]
    exact h
  exact ⟨hf,IsBaseChange.of_equiv (LinearEquiv.ofBijective u (hg.bijective ht u hu)) he⟩

end Cartesian

end
end ConjectureE.Gabber
