import ConjectureE.Gabber.CartesianRank

/-! # Cartesian maps over the identity and multiplication by a unit -/

namespace ConjectureE.Gabber
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open scoped TensorProduct
open Algebra.TensorProduct
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

namespace Cartesian

theorem of_equiv (e : M ≃ₗ[R] N) : Cartesian (RingHom.id R) e := by
  apply (compare (S := R) rfl e.toLinearMap).mpr
  apply IsBaseChange.of_equiv ((TensorProduct.lid R M).trans e)
  intro x
  rw [LinearEquiv.trans_apply,TensorProduct.lid_tmul,one_smul]
  rfl

theorem id_bijective {f : M → N} (h : Cartesian (RingHom.id R) f) :
    Function.Bijective f := by
  let e := (TensorProduct.lid R M).symm.trans h.equiv
  have he : f = e := by
    funext x
    change f x = h.equiv ((TensorProduct.lid R M).symm x)
    rw [TensorProduct.lid_symm_apply,h.equiv_tmul,one_smul]
  rw [he]
  exact e.bijective

def idEquiv {f : M → N} (h : Cartesian (RingHom.id R) f) : M ≃ₗ[R] N :=
  LinearEquiv.ofBijective
    ({ toFun := f, map_add' := h.lin.add, map_smul' := h.lin.smul } : M →ₗ[R] N) h.id_bijective

theorem scale {P : Type} [AddCommGroup P] [Module S P] {σ : R →+* S}
    {f : M → P} (h : Cartesian σ f) (s : Sˣ) :
    Cartesian σ (fun m => s.val • f m) :=
  (of_equiv (LinearEquiv.smulOfUnit (M := P) s)).comp h

theorem ring_unit (σ : R →+* S) (s : Sˣ) :
    Cartesian σ (fun t => s.val * σ t) :=
  (ring σ).scale s

end Cartesian

end
end ConjectureE.Gabber
