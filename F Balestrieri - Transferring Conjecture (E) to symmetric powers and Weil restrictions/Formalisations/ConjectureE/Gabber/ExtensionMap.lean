import Mathlib.RingTheory.Etale.Basic
import ConjectureE.Gabber.TransferRank

/-! # Change of base of affine probes over a fixed algebra -/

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

attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable [Algebra R A] [Algebra R B] [Algebra R C]
namespace Extension

variable (B)

def induced (f : A →ₐ[R] C) : A ⊗[R] B →ₐ[R] C ⊗[R] B :=
  Algebra.TensorProduct.map f (AlgHom.id R B)

theorem induced_left (f : A →ₐ[R] C) :
    (induced B f).toRingHom.comp (algebraMap A (A ⊗[R] B)) =
    (algebraMap C (C ⊗[R] B)).comp f.toRingHom :=
  congrArg AlgHom.toRingHom (map_comp_includeLeft f (AlgHom.id R B))

theorem induced_right (f : A →ₐ[R] C) :
    (induced B f).toRingHom.comp (algebraMap B (A ⊗[R] B)) =
    algebraMap B (C ⊗[R] B) :=
  congrArg AlgHom.toRingHom (map_comp_includeRight f (AlgHom.id R B))

theorem induced_id :
    (induced B (AlgHom.id R A)).toRingHom = RingHom.id (A ⊗[R] B) :=
  congrArg AlgHom.toRingHom (Algebra.TensorProduct.map_id (R := R) (S := R) (A := A) (B := B))

theorem induced_comp [Algebra R S] (f : A →ₐ[R] C) (g : C →ₐ[R] S) :
    (induced B (g.comp f)).toRingHom =
      (induced B g).toRingHom.comp (induced B f).toRingHom :=
  congrArg AlgHom.toRingHom (map_comp g f (AlgHom.id R B) (AlgHom.id R B))

theorem etale [Algebra.Etale R A] : Algebra.Etale B (A ⊗[R] B) := by
  let e : B ⊗[R] A ≃ₐ[B] A ⊗[R] B :=
    { (Algebra.TensorProduct.comm R B A).toRingEquiv with
      commutes' := fun b => Algebra.TensorProduct.comm_tmul R b (1 : A) }
  exact Algebra.Etale.of_equiv e

theorem scale [Module.Finite R B] [Module.Free R B] (p : PrimeSpectrum A) :
    Module.rankAtStalk (A ⊗[R] B) p = Module.finrank R B := by
  rw [Module.rankAtStalk_baseChange,Module.rankAtStalk_eq_finrank_of_free]
  rfl

end Extension

end
end ConjectureE.Gabber
