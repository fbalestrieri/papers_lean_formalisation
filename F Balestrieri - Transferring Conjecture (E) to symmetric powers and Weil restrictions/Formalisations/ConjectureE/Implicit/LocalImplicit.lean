import ConjectureE.Implicit.ImplicitCoefficients

/-! # Implicit equations with a point over a local ring -/

open MvPolynomial TrivSqZeroExt
namespace ConjectureE.Implicit
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {R S O I : Type} [CommRing R] [CommRing S] [CommRing O] [IsLocalRing O]
  [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem residue_origin (a : R →+* O) :
    (IsLocalRing.residue O).comp (a.comp (constantCoeff (σ := I))) =
      origin ((IsLocalRing.residue O).comp a) := by
  rw [origin,eval₂Hom_zero,RingHom.comp_assoc]

/-- At the origin, the equations must vanish over the local ring
itself. Invertibility of the linear system can be tested after reduction. -/
theorem solve_local (a : R →+* O) (p : MvPolynomial I S) (L : I → S →+ R)
    (hg : ∀ i, a (L i (constantCoeff p)) = 0)
    (ht : ∀ v : I → IsLocalRing.ResidueField O,
      (∀ j, ∑ i, v i * ((IsLocalRing.residue O).comp a) (L j (linear i p)) = 0) → v = 0) :
    ∃ (B : Type) (_ : CommRing B) (s : MvPolynomial I R →+* B) (e : B →+* O),
      (s.comp C).Etale ∧ e.comp s = a.comp constantCoeff ∧
        ∀ i, s (component (L i) p) = 0 := by
  let g := fun i => component (L i) p
  let o := a.comp (constantCoeff (σ := I))
  let r := (IsLocalRing.residue O).comp a
  have he : (IsLocalRing.residue O).comp o = origin (I := I) r := residue_origin a
  have h (i) : o (g i) = 0 := by
    rw [show o = a.comp (constantCoeff (σ := I)) from rfl,RingHom.comp_apply,constantCoeff_eq,
      show g i = component (L i) p from rfl,coeff_component,← constantCoeff_eq,hg]
  apply solve_of_unit o g h
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit,← RingHom.comp_apply,he]
  apply det_ne_zero r g
  · intro i
    rw [← he,RingHom.comp_apply,h,map_zero]
  intro v hv
  apply ht
  intro j
  have H := first_snd r v (component (L j) p)
  rw [show first r v (component (L j) p) = 0 from hv j,snd_zero] at H
  simp only [linear_component] at H
  exact H.symm

end
end ConjectureE.Implicit
