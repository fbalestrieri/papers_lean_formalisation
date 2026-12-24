import ConjectureE.GeometricCohomology.EqualFlags

/-! # Polynomial coordinates of a finite closed subscheme in a chart -/

namespace ConjectureE.GeometricCohomology.Jet
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open MvPolynomial
variable {k K Ω : Type} [Field k] [Field K] [Field Ω] {A B R : Type}
  [CommRing A] [CommRing B] [CommRing R] {ι : Type} {n m d r : ℕ}

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ProjectiveSpace
open ConjectureEGeometry.AuxiliaryProduct
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec (.of k)}
    {j : X ⟶ Proj (projGrading k n)} {i l : Fin (n+1)}
local notation "Idx" => Fin (n+1)
local notation "Poly" R:arg => MvPolynomial (Fin (n+1)) R

open HomogeneousLocalization

theorem coordinates [IsLocalRing A] (x : Spec (.of A) ⟶ X) (j : X ⟶ Proj (projGrading k n))
    (b : k →+* A) (h : x ≫ j ≫ projectiveStructure k n = Spec.map (CommRingCat.ofHom b)) :
    ∃ (v : Idx → A) (i : Idx) (hi : v i = 1), x ≫ j = affinePoint b v i hi := by
  obtain ⟨C,hC⟩ := coordinate_cover (x ≫ j)
  obtain ⟨t,z,hz⟩ := C.openCover.exists_eq (IsLocalRing.closedPoint A)
  let a := C.f t
  have ht : a.opensRange = ⊤ := (IsLocalRing.closedPoint_mem_iff _).mp ⟨z,hz⟩
  haveI := isIso_of_isOpenImmersion_of_opensRange_eq_top a ht
  obtain ⟨c,v,i,hi,he⟩ := hC t
  have hl := affinePoint_natural_morphism c v i hi (inv a)
  rw [← he,IsIso.inv_hom_id_assoc] at hl
  have hb : (Spec.preimage (inv a)).hom.comp c = b := by
    have eq := congrArg (· ≫ projectiveStructure k n) hl
    dsimp only at eq
    rw [Category.assoc,h,affinePoint_over] at eq
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective eq.symm)
  rw [hb] at hl
  exact ⟨_,_,_,hl⟩

end
end ConjectureE.GeometricCohomology.Jet
