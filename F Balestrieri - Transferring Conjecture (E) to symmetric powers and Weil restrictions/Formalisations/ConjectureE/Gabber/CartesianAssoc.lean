import ConjectureE.Gabber.CartesianTensor

/-! # Naturality of the associator for cartesian maps -/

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

theorem assoc {L T : Type} [AddCommGroup L] [Module R L] [AddCommGroup T] [Module S T]
    {u : L → T} (h : Cartesian σ f) (j : Cartesian σ g) (k : Cartesian σ u)
    (x : M ⊗[R] N) (y : L) :
    h.tensorMap (j.tensorMap_cart k) (TensorProduct.assoc R M N L (x ⊗ₜ[R] y)) =
      TensorProduct.assoc S P Q T (h.tensorMap j x ⊗ₜ[S] u y) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [TensorProduct.zero_tmul,map_zero,tensorMap_zero,tensorMap_zero,
      TensorProduct.zero_tmul,map_zero]
  | add x z hx hz =>
    rw [TensorProduct.add_tmul,map_add,tensorMap_add,tensorMap_add,TensorProduct.add_tmul,
      map_add,hx,hz]
  | tmul m n =>
    rw [TensorProduct.assoc_tmul,tensorMap_tmul,tensorMap_tmul,tensorMap_tmul,
      TensorProduct.assoc_tmul]

end Cartesian

end
end ConjectureE.Gabber
