import ConjectureE.EtaleFibre.AffineFundamental
import ConjectureE.Hilbert.GaloisModel

/-! # The section at a rational point determined by an étale path -/

open CategoryTheory CategoryTheory.PreGaloisCategory
open scoped TensorProduct
namespace ConjectureE.EtaleFibre
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {A E Ω : Type} [CommRing A] [Field E] [Algebra A E] [Field Ω] [Algebra A Ω]

def movePoint (C : Cover A) (σ : E ≃ₐ[A] E) : Equiv.Perm (Points C E) where
  toFun x := σ.toAlgHom.comp x
  invFun x := σ.symm.toAlgHom.comp x
  left_inv x := AlgHom.ext fun a => σ.symm_apply_apply (x a)
  right_inv x := AlgHom.ext fun a => σ.apply_symm_apply (x a)

def fibreAction : (E ≃ₐ[A] E) →* Fundamental A E where
  toFun σ := NatIso.ofComponents (fun C => FintypeCat.equivEquivIso (movePoint C σ))
    (fun _ => FintypeCat.hom_ext _ _ fun _ => rfl)
  map_one' := Iso.ext (NatTrans.ext (funext fun _ => FintypeCat.hom_ext _ _ fun _ => rfl))
  map_mul' _ _ := Iso.ext (NatTrans.ext (funext fun _ => FintypeCat.hom_ext _ _ fun _ => rfl))

abbrev Closure := AlgebraicClosure ℚ

abbrev residueAlgebra (q : A →+* ℚ) : Algebra A Closure :=
  ((algebraMap ℚ Closure).comp q).toAlgebra

def residueAction (q : A →+* ℚ) :
    letI := residueAlgebra q
    Hilbert.Absolute →* (Closure ≃ₐ[A] Closure) := by
  letI := residueAlgebra q
  exact {
    toFun := fun σ => AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun a => σ.commutes (q a)
    map_one' := AlgEquiv.ext fun _ => rfl
    map_mul' := fun _ _ => AlgEquiv.ext fun _ => rfl }

abbrev RationalPath (Ω : Type) [Field Ω] [Algebra A Ω] (q : A →+* ℚ) :=
  letI := residueAlgebra q
  fibreFunctor A Ω ≅ fibreFunctor A Closure

/-- The arithmetic Galois action on the rational fibre transported
back to the geometric generic fibre along the chosen path. -/
def sectionAt (q : A →+* ℚ) (T : RationalPath Ω q) :
    Hilbert.Absolute →* Fundamental A Ω := by
  letI := residueAlgebra q
  exact (Aut.autMulEquivOfIso T).symm.toMonoidHom.comp (fibreAction.comp (residueAction q))

theorem sectionAt_apply (q : A →+* ℚ) (T : RationalPath Ω q) (σ : Hilbert.Absolute)
    (C : Cover A) (x : Points C Ω) (b : C.B) :
    letI := residueAlgebra q
    (pathOfIso T).transport C (onFibre C (sectionAt q T σ) x) b =
      σ ((pathOfIso T).transport C x b) := by
  letI := residueAlgebra q
  let e := (pathOfIso T).transport C
  let y := movePoint C (residueAction q σ) (e x)
  exact DFunLike.congr_fun (e.apply_symm_apply y) b

/-- Paths preserve equal values of sections even on different sheets. -/
theorem Path.agree [IsDomain A] [IsIntegrallyClosed A] (T : Path A Ω E)
    (inj : Function.Injective (algebraMap A Ω)) (C : Cover A) (x y : Points C Ω)
    {b : C.B} (h : x b = y b) : T.transport C x b = T.transport C y b := by
  obtain ⟨D,z,f,g,rfl,rfl⟩ := pair C C x y
  have he : z (f b - g b) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact h
  have H := T.vanishes inj D z he
  rw [map_sub,sub_eq_zero] at H
  rw [T.naturality,T.naturality]
  exact H

end
end ConjectureE.EtaleFibre
