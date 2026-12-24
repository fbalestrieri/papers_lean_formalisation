import ConjectureE.CoverDescent.CommonGenerization
import ConjectureE.SmoothDimension.RelativeDimension

/-! # A hypersurface chart about a chosen point of a smooth map -/

open TopologicalSpace Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.CoverDescent
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {X Y T P : Scheme.{0}}

variable {R A : Type} [CommRing R] [CommRing A]

theorem smooth_chart [Nontrivial R] (p : X ⟶ Spec (.of R)) [Smooth p] (x : X) :
    ∃ (A : CommRingCat.{0}) (j : Spec A ⟶ X) (i : R →+* A) (n : ℕ),
      IsOpenImmersion j ∧ x ∈ Set.range j ∧ j ≫ p = Spec.map (CommRingCat.ofHom i) ∧
      Nonempty (Chart (Option (Fin n)) i) := by
  obtain ⟨S,j,f,n,hj,⟨y,hy⟩,e,hf⟩ := SmoothDimension.chart_dimension p x
  obtain ⟨g,eg,hg⟩ := hf.exists_etale_mvPolynomial
  let B := MvPolynomial (Fin n) R
  letI : Algebra B S := g.toAlgebra
  haveI : Algebra.Etale B S := RingHom.etale_algebraMap.mp hg
  obtain ⟨a,ha,h⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := B) y.asIdeal
  let A := Localization.Away a
  let l := Spec.map (CommRingCat.ofHom (algebraMap S A))
  have hy' : y ∈ Set.range l := by
    have H := PrimeSpectrum.localization_away_comap_range A a
    exact (eq_iff_iff.mp congr(y ∈ $H)).mpr ha
  obtain ⟨z,hz⟩ := hy'
  obtain ⟨P⟩ := Algebra.IsStandardEtale.nonempty_standardEtalePresentation (R := B) (S := A)
  let i := (algebraMap S A).comp f
  have hi : (algebraMap B A).comp MvPolynomial.C = i := by
    rw [IsScalarTower.algebraMap_eq B S A,RingHom.comp_assoc]
    exact congrArg ((algebraMap S A).comp ·) eg
  refine ⟨.of A,l ≫ j,i,n,inferInstance,⟨z,(congrArg j hz).trans hy⟩,?_,⟨Chart.ofEtale i hi P⟩⟩
  rw [Category.assoc,e,← Spec.map_comp]
  rfl

theorem affine_lift {K : Type} [Field K] (b : Spec (.of K) ⟶ X) (j : Spec (.of A) ⟶ X)
    [IsOpenImmersion j] (h : b (IsLocalRing.closedPoint K) ∈ Set.range j) :
    ∃ x : A →+* K, Spec.map (CommRingCat.ofHom x) ≫ j = b := by
  have hr : Set.range b ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    rwa [Subsingleton.elim x (IsLocalRing.closedPoint K)]
  let l := IsOpenImmersion.lift j b hr
  exact ⟨(Spec.preimage l).hom,(congrArg (· ≫ j) (Spec.map_preimage l)).trans
    (IsOpenImmersion.lift_fac ..)⟩

/-- Choose a hypersurface chart through the generic point of the section. -/
theorem chart_with_section [IsDomain R] [IsIntegral X] (p : X ⟶ Spec (.of R)) [Smooth p]
    (s : Spec (.of R) ⟶ X) (hs : s ≫ p = 𝟙 _) :
    ∃ (A : CommRingCat.{0}) (j : Spec A ⟶ X) (i : R →+* A) (n : ℕ),
      IsDomain A ∧ IsOpenImmersion j ∧ j ≫ p = Spec.map (CommRingCat.ofHom i) ∧
      i.Smooth ∧ Nonempty (Chart (Option (Fin n)) i) ∧
      ∃ o : A →+* FractionRing R, o.comp i = algebraMap R _ := by
  let K := FractionRing R
  let l := Spec.map (CommRingCat.ofHom (algebraMap R K))
  obtain ⟨A,j,i,n,hj,h,e,D⟩ := smooth_chart p ((l ≫ s) (IsLocalRing.closedPoint K))
  obtain ⟨o,ho⟩ := affine_lift (l ≫ s) j h
  haveI : Nonempty (Spec A) := ⟨Spec.map (CommRingCat.ofHom o) (IsLocalRing.closedPoint K)⟩
  have hi : i.Smooth := (HasRingHomProperty.Spec_iff (P := @Smooth)
    (φ := CommRingCat.ofHom i)).mp (by rw [← e]; infer_instance)
  refine ⟨A,j,i,n,(affine_isIntegral_iff _).mp (isIntegral_of_isOpenImmersion j),hj,e,hi,D,o,?_⟩
  suffices H : CommRingCat.ofHom i ≫ CommRingCat.ofHom o =
      CommRingCat.ofHom (algebraMap R K) from congrArg CommRingCat.Hom.hom H
  apply Spec.map_injective
  rw [Spec.map_comp,← e,← Category.assoc,ho,Category.assoc,hs,Category.comp_id]

end
end ConjectureE.CoverDescent
