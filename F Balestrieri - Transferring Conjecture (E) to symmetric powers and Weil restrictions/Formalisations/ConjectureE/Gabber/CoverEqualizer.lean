import ConjectureE.Gabber.CartesianPushout

/-! # Sections agreeing on the two projections -/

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

namespace Cech

open Algebra.TensorProduct

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

abbrev first : S →ₐ[R] S ⊗[R] S := includeLeft
abbrev second : S →ₐ[R] S ⊗[R] S := includeRight

variable {R S} {A : Type} [CommRing A] [Algebra R A]
    {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    [AddCommGroup P] [Module (S ⊗[R] S) P]

theorem equalizer [Module.FaithfullyFlat R S]
    {u : M → N} (h : Cartesian (algebraMap R S) u)
    {f g : N → P} (hf : LinearOver (first R S).toRingHom f)
    (hg : Cartesian (second R S).toRingHom g) (hc : ∀ m, f (u m) = g (u m))
    (x : N) (hx : f x = g x) : ∃! y, u y = x := by
  letI := Module.compHom N (algebraMap R S)
  haveI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI := Module.compHom P (first R S).toRingHom
  haveI : IsScalarTower S (S ⊗[R] S) P := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let i : M →ₗ[R] N := h.lin.linear
  have hi : IsBaseChange S i := (Cartesian.compare rfl i).mp h
  obtain ⟨e,he⟩ := hg.tensor_equiv (R := R) (S := S) (A := S)
  let a : N →ₗ[S] P := hf.linear
  have H : e.toLinearMap.comp (Coaction.canonical hi) = a := by
    apply hi.algHom_ext
    intro m
    rw [LinearMap.comp_apply,Coaction.canonical_apply,LinearEquiv.coe_coe,he,
      ← Algebra.TensorProduct.one_def,one_smul]
    exact (hc m).symm
  apply Coaction.descend hi
  apply e.injective
  change e.toLinearMap.comp (Coaction.canonical hi) x = _
  rw [H,he,← Algebra.TensorProduct.one_def,one_smul]
  exact hx

end Cech

end
end ConjectureE.Gabber
