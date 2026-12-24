import ConjectureE.Gabber.CartesianTensor

/-! # Finite products and base change of bases -/

namespace ConjectureE.Gabber
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open scoped TensorProduct
open TensorProduct Module
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {σ : R →+* S} {f : M → N}

namespace Cartesian
variable {ι : Type} (h : Cartesian σ f)

def basis (b : Basis ι R M) : Basis ι S N := by
  letI := σ.toAlgebra
  exact (b.baseChange S).map h.equiv

theorem basis_apply (b : Basis ι R M) (i : ι) : h.basis b i = f (b i) := by
  letI := σ.toAlgebra
  rw [basis,Basis.map_apply,Basis.baseChange_apply,h.equiv_tmul,one_smul]

include h in
theorem pi (ι : Type) [Fintype ι] [DecidableEq ι] :
    Cartesian σ (fun (x : ι → M) i => f (x i)) := by
  letI := σ.toAlgebra
  let e : (S ⊗[R] (ι → M)) ≃ₗ[S] (ι → N) := (piRight R S S (fun _ : ι => M)).trans
    (LinearEquiv.piCongrRight (fun _ => h.equiv))
  have he (x : ι → M) : e (1 ⊗ₜ[R] x) = fun i => f (x i) := by
    funext i
    change h.equiv (1 ⊗ₜ[R] x i) = _
    rw [h.equiv_tmul,one_smul]
  have eq : (fun (x : ι → M) i => f (x i)) = e ∘ (fun x => (1 : S) ⊗ₜ[R] x) :=
    funext fun x => (he x).symm
  rw [eq]
  exact (of_equiv e).comp (tensor R S _)

end Cartesian

end
end ConjectureE.Gabber
