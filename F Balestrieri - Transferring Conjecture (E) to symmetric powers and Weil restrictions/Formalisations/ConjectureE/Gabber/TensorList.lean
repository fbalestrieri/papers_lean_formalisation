import ConjectureE.Gabber.CartesianBases

/-! # Tensoring with a list of sections and the basis criterion -/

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
variable {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] {d r m n : ℕ}

open TensorProduct

variable (R M)

def tensorList
    (w : Fin m → N) : (Fin m → M) →ₗ[R] (M ⊗[R] N) where
  toFun x := ∑ i, x i ⊗ₜ[R] w i
  map_add' x y := by simp [add_tmul,Finset.sum_add_distrib]
  map_smul' t x := by simp only [RingHom.id_apply,Pi.smul_apply,Finset.smul_sum,TensorProduct.smul_tmul']

theorem tensorList_apply (w : Fin m → N) (x : Fin m → M) :
    tensorList R M w x = ∑ i, x i ⊗ₜ[R] w i := rfl

theorem tensorList_bijective (b : Basis (Fin m) R N) :
    Function.Bijective (tensorList R M b) := by
  let e := (TensorProduct.congr (LinearEquiv.refl R M) b.equivFun).trans
    (TensorProduct.piScalarRight R R M (Fin m))
  have he (z : M ⊗[R] N) : tensorList R M b (e z) = z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul x y =>
      rw [tensorList_apply]
      change ∑ i, (b.equivFun y i • x) ⊗ₜ[R] b i = _
      simp only [smul_tmul,← tmul_sum,b.sum_equivFun]
  have h : tensorList R M b = e.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := e.surjective x
    exact (he z).trans (e.symm_apply_apply _).symm
  rw [h]
  exact e.symm.bijective

end
end ConjectureE.Gabber
