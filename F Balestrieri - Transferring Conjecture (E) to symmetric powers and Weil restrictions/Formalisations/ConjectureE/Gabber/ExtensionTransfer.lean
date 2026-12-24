import ConjectureE.Gabber.ExtensionMap
import ConjectureE.Gabber.MarkedModules

/-! # Restriction of scalars over affine pullbacks -/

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

def under (M : ModObj (A ⊗[R] B)) : ModObj A := by
  letI := Module.compHom M.obj (algebraMap A (A ⊗[R] B))
  exact mods A M.obj

theorem restrict {M : ModObj (A ⊗[R] B)} {N : ModObj (C ⊗[R] B)}
    (f : A →ₐ[R] C) {g : M → N} (h : Cartesian (induced B f).toRingHom g) :
    Cartesian f.toRingHom (show under M → under N from g) := by
  letI := f.toAlgebra
  letI := (induced B f).toAlgebra
  letI : Algebra A (C ⊗[R] B) :=
    ((algebraMap C (C ⊗[R] B)).comp f.toRingHom).toAlgebra
  letI : SMul A (C ⊗[R] B) := (inferInstance : Algebra A (C ⊗[R] B)).toSMul
  haveI : IsScalarTower R A C := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  haveI : IsScalarTower A C (C ⊗[R] B) := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower R (A ⊗[R] B) (C ⊗[R] B) :=
    IsScalarTower.of_algebraMap_eq' (induced B f).comp_algebraMap.symm
  haveI : IsScalarTower A (A ⊗[R] B) (C ⊗[R] B) :=
    IsScalarTower.of_algebraMap_eq' (induced_left B f).symm
  haveI : IsScalarTower B (A ⊗[R] B) (C ⊗[R] B) :=
    IsScalarTower.of_algebraMap_eq' (induced_right B f).symm
  haveI : Algebra.IsPushout A C (A ⊗[R] B) (C ⊗[R] B) :=
    (Algebra.IsPushout.comp_iff R A B (A ⊗[R] B)).mp inferInstance
  letI := Module.compHom M.obj (algebraMap A (A ⊗[R] B))
  letI := Module.compHom N.obj (algebraMap C (C ⊗[R] B))
  haveI : IsScalarTower A (A ⊗[R] B) M.obj := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  haveI : IsScalarTower C (C ⊗[R] B) N.obj := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨e,he⟩ := Cartesian.pushout_equiv (R := A) (S := C)
    (A := A ⊗[R] B) (B := C ⊗[R] B) h
  have hg : LinearOver f.toRingHom g := by
    refine ⟨h.lin.add,fun a m => ?_⟩
    change g (algebraMap A (A ⊗[R] B) a • m) = algebraMap C (C ⊗[R] B) (f a) • g m
    rw [h.lin.smul]
    exact congrArg (· • g m) (DFunLike.congr_fun (induced_left B f) a)
  letI := Module.compHom N.obj f.toRingHom
  haveI : IsScalarTower A C N.obj := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hg' : IsBaseChange C hg.linear := by
    refine IsBaseChange.of_equiv e (fun x => ?_)
    rw [he,map_one,one_smul]
    rfl
  exact ⟨hg,hg'⟩

variable [Module.Free R B] [Module.Finite R B] (M : ModObj (A ⊗[R] B))
  [Module.Finite (A ⊗[R] B) M] [Module.Projective (A ⊗[R] B) M]

theorem finite_projective : Module.Finite A (under M) ∧ Module.Projective A (under M) := by
  letI := Module.compHom M.obj (algebraMap A (A ⊗[R] B))
  haveI : IsScalarTower A (A ⊗[R] B) M.obj := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact projective_restrict (R := A) (S := A ⊗[R] B) (M := M.obj)

theorem transfer [Nontrivial R] [Nontrivial B] {k : Type} [Field k] [Infinite k]
    [Algebra k (A ⊗[R] B)] {d m : ℕ} (h : Generated k (A ⊗[R] B) d)
    (hr : ∀ q : PrimeSpectrum (A ⊗[R] B), Module.rankAtStalk M q = m)
    (p : PrimeSpectrum A) :
    Module.rankAtStalk (under M) p = m * Module.finrank R B := by
  haveI := p.nontrivial
  have ht := scale (B := B) p (R := R)
  haveI : Nontrivial (A ⊗[R] B) := by
    rw [Module.rankAtStalk_eq_finrank_of_free] at ht
    apply (Module.finrank_pos_iff_of_free A _).mp
    change Module.finrank A (A ⊗[R] B) = Module.finrank R B at ht
    rw [ht,Module.finrank_pos_iff_of_free]
    infer_instance
  letI := Module.compHom M.obj (algebraMap A (A ⊗[R] B))
  haveI : IsScalarTower A (A ⊗[R] B) M.obj := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact (KZero.transfer_rank h hr p).trans (congrArg (m * ·) ht)

end Extension

end
end ConjectureE.Gabber
