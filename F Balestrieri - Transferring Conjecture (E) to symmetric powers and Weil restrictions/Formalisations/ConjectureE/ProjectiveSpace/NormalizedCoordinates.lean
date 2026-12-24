import ConjectureE.ProjectiveSpace.ProjectiveSimplyConnected

/-! # Normalized coordinates on an embedded projective scheme -/

open AlgebraicGeometry CategoryTheory
open ConjectureEGeometry.AuxiliaryProduct
open HomogeneousLocalization
namespace ConjectureE.ProjectiveSpace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k E : Type} [Field k] {n : ℕ}

local notation "G" => projGrading k n
local notation "Xv" j:arg => MvPolynomial.X (R := k) j

section Field
variable [Field E] (c : k →+* E)

/-- Extract coordinates from a morphism to projective space, with the
chosen base field map and one coordinate equal to one. -/
theorem exists_coordinates (x : Spec (.of E) ⟶ Proj G)
    (hx : x ≫ projectiveStructure k n = Spec.map (CommRingCat.ofHom c)) :
    ∃ (a : Fin (n+1) → E) (i : Fin (n+1)) (h : a i = 1), x = affinePoint c a i h := by
  obtain ⟨i,y,hy⟩ := (standardCover k n).exists_eq (x (IsLocalRing.closedPoint E))
  change chartMap k i y = _ at hy
  have hr : Set.range x ⊆ Set.range (chartMap k i) := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint E)]
    exact ⟨y,hy⟩
  let r := Spec.preimage (IsOpenImmersion.lift (chartMap k i) x hr)
  have he : x = affinePoint (r.hom.comp (chartConstants k i)) (r.hom ∘ coordinate k i)
      i (by simp [coordinate_self]) := by
    rw [← affinePoint_natural (chartConstants k i) (coordinate k i) i (coordinate_self i) r.hom,
      universal_coordinate]
    change x = Spec.map r ≫ chartMap k i
    rw [Spec.map_preimage,IsOpenImmersion.lift_fac]
  have hc : r.hom.comp (chartConstants k i) = c := by
    rw [he,affinePoint_over] at hx
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hx)
  rw [hc] at he
  exact ⟨_,i,_,he⟩

end Field

section Ring
variable [CommRing E] (c : k →+* E)

theorem affinePoint_homogeneous (a : Fin (n+1) → E) (i : Fin (n+1)) (hi : a i = 1)
    {d : ℕ} (hd : 0 < d) {f : MvPolynomial (Fin (n+1)) k} (hf : f.IsHomogeneous d) :
    affinePoint c a i hi ⁻¹ᵁ Proj.basicOpen G f =
      PrimeSpectrum.basicOpen (MvPolynomial.eval₂Hom c a f) := by
  let r := MvPolynomial.eval₂Hom c a
  have he : r (Xv i) = 1 := by simp [r,hi]
  have hu : IsUnit (r (Xv i)) := he ▸ isUnit_one
  have eval : fractionEval r hu (Away.isLocalizationElem (𝒜 := G)
      (MvPolynomial.isHomogeneous_X k i) hf) = r f := by
    simp only [fractionEval,RingHom.comp_apply,HomogeneousLocalization.algebraMap_apply,
      Away.isLocalizationElem,Away.val_mk]
    rw [Localization.awayLift_mk r _ _ 1 (by rw [he,one_mul])]
    simp
  rw [affinePoint,onChart, Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen G
    (MvPolynomial.isHomogeneous_X k i) Nat.zero_lt_one hf hd]
  change _ = PrimeSpectrum.basicOpen (r f)
  rw [← eval]
  rfl
end Ring

end
end ConjectureE.ProjectiveSpace
