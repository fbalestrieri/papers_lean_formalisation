import ConjectureE.Gabber.CoactionDescent
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # Faithfully flat equalizers for base changes of modules -/

namespace ConjectureE.Gabber
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open TensorProduct
open scoped TensorProduct
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable [Algebra R S] {M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

namespace Coaction

variable [Module S N] [IsScalarTower R S N] {f : M →ₗ[R] N} (h : IsBaseChange S f)

def canonical : N →ₗ[S] S ⊗[R] N :=
  h.lift ((TensorProduct.mk R S N 1).comp f)

theorem canonical_apply (m : M) : canonical h (f m) = (1 ⊗ₜ[R] f m) :=
  h.lift_eq _ m

theorem canonical_descent : Descent (canonical h) where
  counit x := LinearMap.congr_fun (show (multiply R S N).comp (canonical h) = LinearMap.id by
    apply h.algHom_ext
    intro m
    rw [LinearMap.comp_apply,canonical_apply,multiply_tmul,one_smul,LinearMap.id_apply]) x
  coassoc x := LinearMap.congr_fun
    (show ((diff (canonical h)).baseChange S).comp (canonical h) = 0 by
      apply h.algHom_ext
      intro m
      rw [LinearMap.comp_apply,canonical_apply,LinearMap.baseChange_tmul]
      change ((1 : S) ⊗ₜ[R] (canonical h (f m) - 1 ⊗ₜ[R] f m)) = 0
      rw [canonical_apply,sub_self,tmul_zero]) x

theorem canonical_tensor (t : S ⊗[R] M) :
    canonical h (h.equiv t) = f.lTensor S t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | tmul s m =>
    rw [h.equiv_tmul,map_smul,canonical_apply,smul_tmul',smul_eq_mul,mul_one,LinearMap.lTensor_tmul]

variable [Module.FaithfullyFlat R S]

include h in
theorem injective : Function.Injective f := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro m hm
  apply (Module.FaithfullyFlat.one_tmul_eq_zero_iff R M (A := S) m).mp
  rw [← h.equiv_symm_apply,hm,map_zero]

theorem equalizer : Function.Exact f (diff (canonical h)) := by
  apply Module.FaithfullyFlat.lTensor_reflects_exact R S
  intro t
  change (diff (canonical h)).baseChange S t = 0 ↔ _
  rw [(canonical_descent h).exact]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := h.equiv.surjective x
    exact ⟨y,(canonical_tensor h y).symm.trans hx⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,canonical_tensor h x⟩

theorem descend (x : N) (hx : canonical h x = 1 ⊗ₜ[R] x) : ∃! y, f y = x := by
  obtain ⟨y,hy⟩ := (equalizer h x).mp (sub_eq_zero.mpr hx)
  exact ⟨y,hy,fun z hz => injective h (hz.trans hy.symm)⟩

end Coaction

end
end ConjectureE.Gabber
