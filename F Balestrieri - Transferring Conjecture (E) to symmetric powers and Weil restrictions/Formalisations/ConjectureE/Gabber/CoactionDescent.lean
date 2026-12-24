import Mathlib.RingTheory.Flat.IsBaseChange

/-! # Effective affine descent in coaction form -/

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

variable [Module S M] [IsScalarTower R S M]

def multiply (R S M : Type*) [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M]
    [Module R M] [Module S M] [IsScalarTower R S M] : S ⊗[R] M →ₗ[S] M :=
  (isBaseChange R M S).lift LinearMap.id

theorem multiply_tmul (s : S) (m : M) : multiply R S M (s ⊗ₜ[R] m) = s • m := by
  have he : multiply R S M (1 ⊗ₜ[R] m) = m :=
    (isBaseChange R M S).lift_eq LinearMap.id m
  calc
    _ = multiply R S M (s • (1 ⊗ₜ[R] m)) := by rw [smul_tmul',smul_eq_mul,mul_one]
    _ = _ := by rw [map_smul,he]

variable (ρ : M →ₗ[S] S ⊗[R] M)

def diff : M →ₗ[R] S ⊗[R] M := ρ.restrictScalars R - TensorProduct.mk R S M 1

structure Descent : Prop where
  counit : ∀ m, multiply R S M (ρ m) = m
  coassoc : ∀ m, (diff ρ).baseChange S (ρ m) = 0

theorem contract (t : S ⊗[R] M) :
    multiply R S (S ⊗[R] M) ((diff ρ).baseChange S t) = ρ (multiply R S M t) - t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,map_add,hx,hy,map_add,map_add]
    abel
  | tmul s m =>
    rw [LinearMap.baseChange_tmul,multiply_tmul,multiply_tmul,map_smul]
    change s • (ρ m - (1 ⊗ₜ[R] m)) = _
    rw [smul_sub,smul_tmul',smul_eq_mul,mul_one]

theorem Descent.exact (h : Descent ρ) : Function.Exact ρ ((diff ρ).baseChange S) := by
  intro t
  constructor
  · intro ht
    refine ⟨multiply R S M t,sub_eq_zero.mp ?_⟩
    rw [← contract,ht,map_zero]
  · rintro ⟨m,rfl⟩
    exact h.coassoc m

theorem Descent.effective [Module.Flat R S] (h : Descent ρ) :
    IsBaseChange S (LinearMap.ker (diff ρ)).subtype := by
  refine IsBaseChange.of_left_exact S _ _ _ (f' := ρ) (g' := (diff ρ).baseChange S)
    ?_ ?_ (isBaseChange R M S) (isBaseChange R _ S)
    (LinearMap.exact_subtype_ker_map (diff ρ)) Subtype.val_injective
    (h.exact ρ) (Function.LeftInverse.injective h.counit)
  · ext x
    exact (sub_eq_zero.mp x.property).symm
  · ext x
    exact (LinearMap.baseChange_tmul _ _ _).symm

end Coaction

end
end ConjectureE.Gabber
