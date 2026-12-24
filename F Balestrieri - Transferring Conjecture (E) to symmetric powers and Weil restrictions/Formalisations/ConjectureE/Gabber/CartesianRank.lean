import ConjectureE.Gabber.FaithfulReflection
import ConjectureE.Gabber.PowerNormalisation
import Mathlib.RingTheory.Finiteness.Descent

/-! # Descent of finite projectivity and rank -/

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

open Module
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {σ : R →+* S} {f : M → N}

namespace Cartesian

def equiv (h : Cartesian σ f) :
    letI := σ.toAlgebra
    (S ⊗[R] M) ≃ₗ[S] N := by
  letI := σ.toAlgebra
  letI := Module.compHom N σ
  haveI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact h.base.equiv

theorem equiv_tmul (h : Cartesian σ f) (s : S) (m : M) :
    letI := σ.toAlgebra
    h.equiv (s ⊗ₜ[R] m) = s • f m := by
  letI := σ.toAlgebra
  letI := Module.compHom N σ
  haveI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact h.base.equiv_tmul s m

theorem kernel {P Q : Type} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module S Q]
    {g : P → Q} (h : Cartesian σ f) (hg : Cartesian σ g) (hs : σ.Flat)
    (d : M →ₗ[R] P) (e : N →ₗ[S] Q) (hc : ∀ x, e (f x) = g (d x))
    (v : LinearMap.ker d → LinearMap.ker e) (hv : ∀ x, (v x).val = f x.val) : Cartesian σ v := by
  letI := σ.toAlgebra
  haveI : Module.Flat R S := RingHom.flat_algebraMap_iff.mp hs
  letI := Module.compHom N σ
  letI := Module.compHom Q σ
  haveI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI : IsScalarTower R S Q := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have l : LinearOver σ v := by
    constructor
    · intro a b
      exact Subtype.ext (by rw [hv,Submodule.coe_add,Submodule.coe_add,hv,hv,h.lin.add])
    · intro r x
      exact Subtype.ext (by rw [hv,Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,
        hv,h.lin.smul])
  let w : LinearMap.ker d →ₗ[R] LinearMap.ker e := l.linear
  apply (compare rfl w).mpr
  exact IsBaseChange.of_left_exact S w h.lin.linear hg.lin.linear (f' := e.ker.subtype)
    (g' := e) (LinearMap.ext fun x => (hv x).symm) (LinearMap.ext fun x => (hc x).symm)
    h.base hg.base (LinearMap.exact_subtype_ker_map d) Subtype.val_injective
    (LinearMap.exact_subtype_ker_map e) Subtype.val_injective

theorem finite [Module.Finite S N] (h : Cartesian σ f) (hs : σ.FaithfullyFlat) :
    Module.Finite R M := by
  letI := σ.toAlgebra
  haveI : Module.FaithfullyFlat R S := RingHom.faithfullyFlat_algebraMap_iff.mp hs
  haveI := Module.Finite.equiv h.equiv.symm
  exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S

theorem flat [Module.Flat S N] (h : Cartesian σ f) (hs : σ.FaithfullyFlat) :
    Module.Flat R M := by
  letI := σ.toAlgebra
  haveI : Module.FaithfullyFlat R S := RingHom.faithfullyFlat_algebraMap_iff.mp hs
  exact (Module.Flat.iff_flat_tensorProduct R M S).mp (Module.Flat.of_linearEquiv h.equiv)

theorem presented [Module.FinitePresentation S N] (h : Cartesian σ f) (hs : σ.FaithfullyFlat) :
    Module.FinitePresentation R M := by
  letI := σ.toAlgebra
  haveI := h.finite hs
  obtain ⟨d,u,hu⟩ := Module.Finite.exists_fin' R M
  haveI := Module.FinitePresentation.of_equiv h.equiv.symm
  let w := u.baseChange S
  haveI : Module.Finite S (LinearMap.ker w) := Module.Finite.of_fg
    (Module.FinitePresentation.fg_ker _ (LinearMap.baseChange_surjective S hu))
  have e (x : Fin d → R) : w ((1 : S) ⊗ₜ[R] x) = 1 ⊗ₜ[R] u x :=
    LinearMap.baseChange_tmul _ _ _
  let v : u.ker → w.ker := fun x => ⟨1 ⊗ₜ[R] x.val,
    by rw [LinearMap.mem_ker,e,LinearMap.mem_ker.mp x.property,TensorProduct.tmul_zero]⟩
  have hv := (tensor R S _).kernel (tensor R S M)
    (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hs).1 u w e v (fun _ => rfl)
  exact Module.finitePresentation_of_surjective u hu (Module.Finite.iff_fg.mp (Cartesian.finite (σ := algebraMap R S) (N := w.ker) (f := v) hv hs))

theorem projective [Module.Finite S N] [Projective S N]
    (h : Cartesian σ f) (hs : σ.FaithfullyFlat) : Projective R M := by
  haveI := Module.finitePresentation_of_projective S N
  haveI := h.presented hs
  haveI := h.flat hs
  exact Module.Flat.projective_of_finitePresentation

theorem rank [Module.Finite R M] [Module.Flat R M] (h : Cartesian σ f) (p : PrimeSpectrum S) :
    rankAtStalk N p = rankAtStalk M (PrimeSpectrum.comap σ p) := by
  letI := σ.toAlgebra
  rw [← rankAtStalk_eq_of_equiv h.equiv,rankAtStalk_baseChange]
  rfl

theorem rank_of_cover [Module.Finite S N] [Module.Flat S N] (h : Cartesian σ f)
    (hs : σ.FaithfullyFlat) {r : ℕ} (hr : ∀ p : PrimeSpectrum S, rankAtStalk N p = r)
    (p : PrimeSpectrum R) : rankAtStalk M p = r := by
  haveI := h.finite hs
  haveI := h.flat hs
  obtain ⟨q,rfl⟩ := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hs).2 p
  rw [← h.rank,hr]

end Cartesian

end
end ConjectureE.Gabber
