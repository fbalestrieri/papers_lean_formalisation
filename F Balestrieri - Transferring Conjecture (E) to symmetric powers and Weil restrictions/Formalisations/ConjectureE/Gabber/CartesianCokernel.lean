import ConjectureE.Gabber.CartesianBases
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact

/-! # Cokernels and products of cartesian modules -/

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

variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {σ : R →+* S} {f : M → N}
namespace Cartesian

theorem cokernel {P Q : Type} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module S Q]
    {g : P → Q} (h : Cartesian σ f) (hg : Cartesian σ g)
    (d : M →ₗ[R] P) (e : N →ₗ[S] Q) (hc : ∀ x, e (f x) = g (d x)) :
    ∃ w : (P ⧸ LinearMap.range d) → (Q ⧸ LinearMap.range e),
      Cartesian σ w ∧ ∀ x, w (Submodule.Quotient.mk x) = Submodule.Quotient.mk (g x) := by
  letI := σ.toAlgebra
  letI := Module.compHom N σ
  letI := Module.compHom Q σ
  letI := Module.compHom (Q ⧸ LinearMap.range e) σ
  haveI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI : IsScalarTower R S Q := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI : IsScalarTower R S (Q ⧸ LinearMap.range e) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let u := ((LinearMap.range e).mkQ.restrictScalars R).comp hg.lin.linear
  have hu : LinearMap.range d ≤ LinearMap.ker u := by
    rintro _ ⟨x,rfl⟩
    change Submodule.Quotient.mk (g (d x)) = (0 : Q ⧸ LinearMap.range e)
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨f x,hc x⟩
  let v := (LinearMap.range d).liftQ u hu
  refine ⟨v,(compare rfl v).mpr ?_,fun _ => rfl⟩
  exact IsBaseChange.of_right_exact S h.lin.linear hg.lin.linear v
    (f := d) (f' := e) (g := (LinearMap.range d).mkQ) (g' := (LinearMap.range e).mkQ)
    (LinearMap.ext fun x => (hc x).symm) (LinearMap.ext fun _ => rfl) h.base hg.base
    (LinearMap.exact_iff.mpr (Submodule.ker_mkQ _)) (Submodule.mkQ_surjective _)
    (LinearMap.exact_iff.mpr (Submodule.ker_mkQ _)) (Submodule.mkQ_surjective _)

theorem family {ι : Type} [Finite ι] {M N : ι → Type}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module S (N i)]
    {u : ∀ i, M i → N i} (h : ∀ i, Cartesian σ (u i)) :
    Cartesian σ (fun (x : ∀ i, M i) i => u i (x i)) := by
  classical
  letI := Fintype.ofFinite ι
  letI := σ.toAlgebra
  let e : (S ⊗[R] (∀ i, M i)) ≃ₗ[S] (∀ i, N i) := (TensorProduct.piRight R S S M).trans
    (LinearEquiv.piCongrRight (fun i => (h i).equiv))
  have he (x : ∀ i, M i) : e (1 ⊗ₜ[R] x) = fun i => u i (x i) := by
    funext i
    change (h i).equiv (1 ⊗ₜ[R] x i) = _
    rw [equiv_tmul,one_smul]
  have eq : (fun (x : ∀ i, M i) i => u i (x i)) = e ∘ (fun x => (1 : S) ⊗ₜ[R] x) :=
    funext fun x => (he x).symm
  rw [eq]
  exact (of_equiv e).comp (tensor R S _)

end Cartesian

end
end ConjectureE.Gabber
