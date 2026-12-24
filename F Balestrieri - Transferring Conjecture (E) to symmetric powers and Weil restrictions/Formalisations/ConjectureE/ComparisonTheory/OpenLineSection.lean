import ConjectureE.ComparisonTheory.OpenLineCoordinates

/-! # An étale section of a smooth map through a specified point -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

namespace Jet.Analytification

open Topology Filter CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ComplexPoints AuxiliaryTopology Hypersurface
open ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
open ConjectureE.SheafLift

namespace SectionLift

open ConjectureE.ComparisonTheory Lefschetz.Analytic
variable {X Y S T B : Scheme.{0}} {p : B ⟶ Spec CField} {f : X ⟶ B}

theorem factor_open (i : Y ⟶ X) [IsOpenImmersion i] (z : Spec CField ⟶ X)
    (hz : z (IsLocalRing.closedPoint ℂ) ∈ Set.range i) :
    ∃ t : Spec CField ⟶ Y, t ≫ i = z := by
  have H : Set.range z ⊆ Set.range i := by
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]
    exact hz
  exact ⟨_,IsOpenImmersion.lift_fac i z H⟩

theorem affine_slice {R : Type} [CommRing R] (p : Spec (.of R) ⟶ Spec CField)
    (r : X ⟶ Spec (.of R)) [Smooth r] (z : Spec CField ⟶ X) (hz : z ≫ r ≫ p = 𝟙 _) :
    ∃ (T : Scheme.{0}) (j : T ⟶ X) (_ : Etale (j ≫ r))
      (t : Spec CField ⟶ T), t ≫ j = z := by
  obtain ⟨A,i,a,n,_,hi,e,ha⟩ := SmoothDimension.chart_dimension r (z (IsLocalRing.closedPoint ℂ))
  obtain ⟨y,hy⟩ := factor_open i z hi
  obtain ⟨g,eg,hg⟩ := ha.exists_etale_mvPolynomial
  let m := Spec.map (CommRingCat.ofHom g)
  let c := affine_space R (Fin n)
  haveI : Etale m := (HasRingHomProperty.Spec_iff (P := @Etale)
    (φ := CommRingCat.ofHom g)).mpr hg
  have E : i ≫ r = m ≫ c := by
    rw [e,← eg]
    unfold m c affine_space sp
    rw [← Spec.map_comp]
    rfl
  have he : (y ≫ m) ≫ c ≫ p = 𝟙 _ := by
    rw [← Category.assoc,Category.assoc y m,← E,← Category.assoc y i,hy,Category.assoc,hz]
  obtain ⟨v,hv,hv'⟩ := coordinate p (y ≫ m) he
  let t := pullback.lift y ((y ≫ m) ≫ c) hv'.symm
  let j := pullback.fst m v ≫ i
  have hj : j ≫ r = pullback.snd m v := by
    rw [show j = _ from rfl,Category.assoc,E,← Category.assoc,pullback.condition,
      Category.assoc,hv,Category.comp_id]
  refine ⟨_,j,?_,t,?_⟩
  · rw [hj]; infer_instance
  · exact (pullback.lift_fst_assoc ..).trans hy

/-- A smooth morphism admits an étale-local section taking any
specified complex value. The neighbourhood is integral and affine. -/
theorem through (p : B ⟶ Spec CField) [IsAffine B] [Smooth p] (r : X ⟶ B) [Smooth r]
    (z : Spec CField ⟶ X) (hz : z ≫ r ≫ p = 𝟙 _) :
    ∃ (C : Scheme.{0}) (_ : IsAffine C) (_ : AlgebraicGeometry.IsIntegral C)
      (l : C ⟶ X) (_ : Etale (l ≫ r)) (c : Spec CField ⟶ C), c ≫ l = z := by
  have he : z ≫ (r ≫ B.isoSpec.hom) ≫ B.isoSpec.inv ≫ p = 𝟙 _ := by
    rw [Category.assoc r,Iso.hom_inv_id_assoc,hz]
  obtain ⟨T,j,hj,t,ht⟩ := affine_slice (R := Γ(B,⊤)) (B.isoSpec.inv ≫ p)
    (r ≫ B.isoSpec.hom) z he
  haveI : Etale (j ≫ r) := by
    have H : Etale ((j ≫ r ≫ B.isoSpec.hom) ≫ B.isoSpec.inv) := inferInstance
    rwa [Category.assoc,Category.assoc,Iso.hom_inv_id,Category.comp_id] at H
  obtain ⟨A,hA,i,_,hi⟩ := integral_chart ((j ≫ r) ≫ p) (t (IsLocalRing.closedPoint ℂ))
  obtain ⟨c,hc⟩ := factor_open i t hi
  refine ⟨Spec A,inferInstance,(affine_isIntegral_iff A).mpr hA,i ≫ j,?_,c,?_⟩
  · rw [Category.assoc]
    infer_instance
  · rw [← Category.assoc,hc,ht]

end SectionLift
end Jet.Analytification

end
end ConjectureE.GeometricCohomology
