import ConjectureE.Gabber.CartesianUnits

/-! # Tensor products of cartesian maps over varying scalar rings -/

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

variable (h : Cartesian σ f) (j : Cartesian σ g)

def tensorMap (h : Cartesian σ f) (j : Cartesian σ g) (x : M ⊗[R] N) : P ⊗[S] Q := by
  letI := σ.toAlgebra
  exact TensorProduct.congr h.equiv j.equiv
    (distribBaseChange R S M N ((1 : S) ⊗ₜ[R] x))

theorem tensorMap_cart : Cartesian σ (h.tensorMap j) := by
  letI := σ.toAlgebra
  let e := (distribBaseChange R S M N).trans (TensorProduct.congr h.equiv j.equiv)
  exact (of_equiv e).comp (tensor R S (M ⊗[R] N))

theorem tensorMap_tmul (m : M) (n : N) :
    h.tensorMap j (m ⊗ₜ[R] n) = f m ⊗ₜ[S] g n := by
  letI := σ.toAlgebra
  rw [tensorMap,distribBaseChange_tmul,TensorProduct.congr_tmul,h.equiv_tmul,j.equiv_tmul,
    one_smul,one_smul]

theorem tensorMap_add (x y : M ⊗[R] N) :
    h.tensorMap j (x+y) = h.tensorMap j x + h.tensorMap j y :=
  (h.tensorMap_cart j).lin.add _ _

theorem tensorMap_zero : h.tensorMap j 0 = 0 := (h.tensorMap_cart j).lin.zero

end Cartesian

end
end ConjectureE.Gabber
