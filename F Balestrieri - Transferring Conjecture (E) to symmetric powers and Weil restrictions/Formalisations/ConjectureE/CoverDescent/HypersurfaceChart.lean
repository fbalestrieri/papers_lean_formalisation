import Mathlib.RingTheory.Etale.StandardEtale

/-! # Presenting smooth charts as principal opens in hypersurfaces -/

open MvPolynomial
namespace ConjectureE.CoverDescent
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
variable {K E : Type} [Field K] [Field E]
variable {σ : Type}

/-- Data for a principal open in an affine hypersurface, including the
point-lifting property and a common denominator for functions. -/
structure Chart (σ : Type) (i : R →+* A) where
  φ : MvPolynomial σ R →+* A
  base : φ.comp C = i
  F : MvPolynomial σ R
  G : MvPolynomial σ R
  nonzero : F ≠ 0
  rel : φ F = 0
  unit : IsUnit (φ G)
  clear : ∀ a : A, ∃ w m, a * (φ G) ^ (m : ℕ) = φ w
  lift : ∀ (E : Type) [Field E] (u : MvPolynomial σ R →+* E),
    u F = 0 → u G ≠ 0 → ∃ q : A →+* E, q.comp φ = u

theorem etale_lift [Algebra B A] (P : StandardEtalePresentation B A)
    (u : Polynomial B →+* K) (hf : u P.f = 0) (hg : u P.g ≠ 0) :
    ∃ q : A →+* K, q.comp (Polynomial.aeval P.x (R := B)).toRingHom = u := by
  letI : Algebra B K := (u.comp Polynomial.C).toAlgebra
  have he : (Polynomial.aeval (u Polynomial.X) (R := B)).toRingHom = u := by
    ext b
    · exact Polynomial.aeval_C _ _
    · exact Polynomial.aeval_X _
  have hx : P.P.HasMap (u Polynomial.X) := by
    change (Polynomial.aeval (u Polynomial.X) (R := B)).toRingHom P.f = 0 ∧
      IsUnit ((Polynomial.aeval (u Polynomial.X) (R := B)).toRingHom P.g)
    rw [he]
    exact ⟨hf,isUnit_iff_ne_zero.mpr hg⟩
  let q := (P.P.lift _ hx).comp P.equivRing.toAlgHom
  refine ⟨q.toRingHom,?_⟩
  ext b
  · change q (Polynomial.aeval P.x (Polynomial.C b)) = u (Polynomial.C b)
    rw [Polynomial.aeval_C]
    exact q.commutes b
  · change q (Polynomial.aeval P.x (Polynomial.X : Polynomial B)) = u Polynomial.X
    rw [Polynomial.aeval_X]
    exact (congrArg (P.P.lift _ hx) P.equivRing_x).trans (P.P.lift_X _ hx)

/-- Standard étale over affine space gives the required chart. -/
def Chart.ofEtale [Nontrivial R] [Algebra (MvPolynomial σ R) A] (i : R →+* A)
    (hi : (algebraMap (MvPolynomial σ R) A).comp C = i)
    (P : StandardEtalePresentation (MvPolynomial σ R) A) : Chart (Option σ) i := by
  let e := optionEquivLeft R σ
  let a := (Polynomial.aeval P.x (R := MvPolynomial σ R)).toRingHom
  refine ⟨a.comp e.toRingEquiv.toRingHom,?_,e.symm P.f,e.symm P.g,?_,?_,?_,?_,?_⟩
  · rw [← hi]
    ext r
    change Polynomial.aeval P.x (e (C r)) = _
    rw [optionEquivLeft_C,Polynomial.aeval_C]
    rfl
  · exact (map_ne_zero_iff e.symm e.symm.injective).mpr P.monic_f.ne_zero
  · change a (e (e.symm _)) = _
    rw [AlgEquiv.apply_symm_apply]
    exact P.hasMap.1
  · change IsUnit (a (e (e.symm _)))
    rw [AlgEquiv.apply_symm_apply]
    exact P.hasMap.2
  · intro x
    obtain ⟨p,n,h⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x x
    refine ⟨e.symm p,n,?_⟩
    change x * a (e (e.symm _)) ^ n = a (e (e.symm _))
    rw [AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply]
    exact h
  · intro E _ u hf hg
    obtain ⟨q,hq⟩ := etale_lift P (u.comp e.symm.toRingEquiv.toRingHom) hf hg
    refine ⟨q,RingHom.ext fun w => ?_⟩
    exact (DFunLike.congr_fun hq (e w)).trans (congrArg u (e.symm_apply_apply w))

end
end ConjectureE.CoverDescent
