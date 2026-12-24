import ConjectureE.BrauerGeometry.MinorsBasis

/-! # The ideal of minors of a finite morphism -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.BrauerGeometry.Minors
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 930000
set_option maxRecDepth 3500

variable {R A S B : CommRingCat.{0}} {X Y Z : Scheme.{0}} {m : ℕ}

def ideal (q : R ⟶ A) (m : ℕ) : Ideal R :=
  letI := q.hom.toAlgebra
  minors R A m

theorem ideal_away [IsNoetherianRing R] (q : R ⟶ A) (hq : q.hom.Finite)
    (s : S ⟶ B) (i : R ⟶ S) (j : A ⟶ B) (h : q ≫ j = i ≫ s)
    (a : R) (hi : letI := i.hom.toAlgebra; IsLocalization.Away a S)
    (hj : letI := j.hom.toAlgebra; IsLocalization.Away (q a) B) :
    (ideal q m).map i.hom = ideal s m := by
  letI := q.hom.toAlgebra
  letI := i.hom.toAlgebra
  letI := j.hom.toAlgebra
  letI := s.hom.toAlgebra
  letI := (q ≫ j).hom.toAlgebra
  haveI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun x =>
    ConcreteCategory.congr_hom h x
  haveI : Module.Finite R A := hq
  haveI := Module.finitePresentation_of_finite R A
  haveI : IsLocalization.Away a S := hi
  haveI : IsLocalizedModule.Away a (IsScalarTower.toAlgHom R A B).toLinearMap := by
    apply isLocalizedModule_iff_isLocalization.mpr
    rw [Algebra.algebraMapSubmonoid,Submonoid.map_powers]
    exact hj
  exact map_minors (S := S) (.powers a) (IsScalarTower.toAlgHom R A B).toLinearMap m

theorem loc_preimage (p : Y ⟶ X) [IsAffineHom p] {U : X.Opens} (hU : IsAffineOpen U)
    (a : Γ(X,U)) :
    letI := (Y.presheaf.map (homOfLE (show p ⁻¹ᵁ X.basicOpen a ≤ p ⁻¹ᵁ U from
      p.preimage_mono (X.basicOpen_le a))).op).hom.toAlgebra
    IsLocalization.Away (p.app U a) Γ(Y,p ⁻¹ᵁ X.basicOpen a) := by
  suffices ∀ (V : Y.Opens) (e : V = Y.basicOpen (p.app U a)) (h : V ≤ p ⁻¹ᵁ U),
      letI := (Y.presheaf.map (homOfLE h).op).hom.toAlgebra
      IsLocalization.Away (p.app U a) Γ(Y,V) by
    exact this _ (by simp) _
  rintro _ rfl _
  exact (hU.preimage p).isLocalization_basicOpen _

/-- The minors of a finite morphism form an ideal sheaf on the base.
Their formation commutes with restriction to every principal affine open. -/
def sheaf [IsLocallyNoetherian X] (p : Y ⟶ X) [IsFinite p] (m : ℕ) :
    X.IdealSheafData where
  ideal U := ideal (p.app U.1) m
  map_ideal_basicOpen U a := by
    haveI := IsLocallyNoetherian.component_noetherian U
    apply ideal_away (p.app U.1) (p.finite_app _ U.2) _ _
      (Y.presheaf.map (homOfLE (p.preimage_mono (X.basicOpen_le a))).op) _ a
      (U.2.isLocalization_basicOpen a) (loc_preimage p U.2 a)
    exact (p.naturality _).symm

end
end ConjectureE.BrauerGeometry.Minors
