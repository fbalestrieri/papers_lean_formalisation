import ConjectureE.Gabber.GenericRank
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! # Avoiding all zeros by a general linear combination -/

namespace ConjectureE.Gabber
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

open Module
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι J : Type}

open MvPolynomial
variable [Algebra k R]

/-- If no field point has algebraically independent coordinates, its image
is contained in a hypersurface defined over the ground field. -/
theorem eliminate
    (x : ι → R) (I : Ideal R)
    (h : ∀ (L : Type) [Field L] [Algebra k L] (f : R →ₐ[k] L),
      I ≤ RingHom.ker f → ¬AlgebraicIndependent k (f ∘ x)) :
    ∃ P : MvPolynomial ι k, P ≠ 0 ∧ aeval x P ∈ I := by
  by_contra! hP
  let e := (aeval x : MvPolynomial ι k →ₐ[k] R)
  let S := (⊥ : Ideal (MvPolynomial ι k)).primeCompl.map e.toMonoidHom
  have hd : Disjoint (I : Set R) S := by
    refine Set.disjoint_left.mpr ?_
    rintro _ hy ⟨P,hp,rfl⟩
    exact hP P hp hy
  obtain ⟨p,hp,hi,hs⟩ := Ideal.exists_le_prime_disjoint I S hd
  let f := IsScalarTower.toAlgHom k R p.ResidueField
  apply h _ f (fun a ha => Ideal.algebraMap_residueField_eq_zero.mpr (hi ha))
  have he : aeval (f ∘ x) = f.comp e := by ext; simp [e]
  rw [algebraicIndependent_iff_injective_aeval,he,RingHom.injective_iff_ker_eq_bot]
  apply le_bot_iff.mp
  intro P hP
  by_contra hn
  have hy : e P ∈ p := Ideal.algebraMap_residueField_eq_zero.mp hP
  exact Set.disjoint_left.mp hs hy ⟨P,hn,rfl⟩

variable [Fintype ι] {d : ℕ}

theorem Generated.avoid (h : Generated k R d) (A : J → ι → R)
    (hr : ∀ (L : Type) [Field L] [Algebra k L] (f : R →ₐ[k] L),
      d < finrank L (Submodule.span L (Set.range fun j => f ∘ A j))) :
    ∃ P : MvPolynomial ι k, P ≠ 0 ∧
      ∀ (L : Type) [Field L] [Algebra k L] (f : R →ₐ[k] L) (x : ι → L),
        (∀ j, ∑ i, f (A j i) * x i = 0) → aeval x P = 0 := by
  let e (j : J) : MvPolynomial ι R := ∑ i, C (A j i) * X i
  let I := Ideal.span (Set.range e)
  have he (L : Type) [Field L] [Algebra k L] (g : MvPolynomial ι R →ₐ[k] L)
      (hg : I ≤ RingHom.ker g) : ¬AlgebraicIndependent k (g ∘ X) := by
    let f := g.comp (IsScalarTower.toAlgHom k R (MvPolynomial ι R))
    intro hi
    apply (hr L f).not_ge
    apply h.rank_bound f hi A
    intro j
    have hz : g (e j) = 0 := hg (Ideal.subset_span (Set.mem_range_self j))
    simp only [e,map_sum,map_mul] at hz
    exact hz
  obtain ⟨P,hP,hI⟩ := eliminate (k := k) X I he
  refine ⟨P,hP,?_⟩
  intro L _ _ f x hx
  let g : MvPolynomial ι R →ₐ[k] L :=
    { eval₂Hom f.toRingHom x with
      commutes' := fun a => by
        change eval₂Hom f.toRingHom x (C (algebraMap k R a)) = _
        rw [eval₂Hom_C]; exact f.commutes a }
  have hg : I ≤ RingHom.ker g := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change eval₂Hom f.toRingHom x (e j) = 0
    simp only [e,map_sum,map_mul,eval₂Hom_C,eval₂Hom_X']
    exact hx j
  have heq : aeval x = g.comp (aeval X : MvPolynomial ι k →ₐ[k] MvPolynomial ι R) := by
    ext i
    rw [aeval_X,AlgHom.comp_apply,aeval_X]
    exact (eval₂Hom_X' _ _ _).symm
  rw [heq]
  exact hg hI

end
end ConjectureE.Gabber
