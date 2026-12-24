import ConjectureE.ComparisonTheory.CurveNormal
import ConjectureE.CurveMap.SmoothNormality

/-! # Smooth projective completions of affine étale charts -/

namespace ConjectureE.ComparisonTheory.Curve
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 500000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Topology Filter
open ConjectureE.GeometricCohomology Node Node.Cohomology Node.Excision Node.Subdivision
open scoped Simplicial unitInterval
attribute [local instance high] Submodule.module Submodule.Quotient.module

open AlgebraicGeometry CategoryTheory.Limits ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open Jet.Analytification

variable {X Y S T U V W : Scheme.{0}} {p : X ⟶ Spec CField}
    {q : Y ⟶ Spec CField} {m n : ℕ}

open AuxiliaryProduct ProjectiveSpace PrincipalOrders CurveMap
attribute [local instance] MvPolynomial.gradedAlgebra

theorem finish_chart (p : X ⟶ Spec CField) [IsProper p] (hp : ProjectiveOver p)
    (f : Y ⟶ X) [Etale f] [IsAffine Y] [AlgebraicGeometry.IsIntegral Y]
    [SmoothOfRelativeDimension 1 (f ≫ p)] (g : Y ⟶ line) [Etale g] :
    ∃ (D : Scheme.{0}) (j : Y ⟶ D) (b : D ⟶ X), IsOpenImmersion j ∧ IsFinite b ∧ j ≫ b = f ∧
      AlgebraicGeometry.IsIntegral D ∧ SmoothOfRelativeDimension 1 (b ≫ p) ∧
      ProjectiveOver (b ≫ p) := by
  haveI := Infinitesimal.etale_quasiFinite f
  haveI : IsAffineHom (f ≫ p) := isAffineHom_of_isAffine _
  haveI := IsSeparated.of_comp f p
  haveI := LocallyOfFiniteType.isLocallyNoetherian (f ≫ p)
  haveI : AlgebraicGeometry.IsNoetherian Y := ⟨⟩
  let C : Curve := ⟨Y,by simpa using SmoothDimension.field_dimension (n := 1) (f ≫ p)⟩
  obtain ⟨D,j,b,hj,hb,he,hn⟩ := complete_normal C g p f
  exact ⟨D.scheme,j,b,hj,hb,he,inferInstance,normal_dimension (b ≫ p) D.dimension hn,
    projective_finite p hp b⟩

theorem affine_chart (p : X ⟶ Spec CField) [SmoothOfRelativeDimension 1 p]
    [AlgebraicGeometry.IsIntegral X] :
    ∃ (Y : Scheme.{0}) (a : Y ⟶ X) (g : Y ⟶ line), IsOpenImmersion a ∧ IsAffine Y ∧
      AlgebraicGeometry.IsIntegral Y ∧ Etale g ∧ g ≫ lineMap = a ≫ p := by
  haveI := SmoothOfRelativeDimension.smooth 1 p
  have h : topologicalKrullDim X = 1 := by simpa using SmoothDimension.field_dimension (n := 1) p
  obtain ⟨x,hx,_⟩ := Jet.point_in p isOpen_univ.isLocallyClosed Set.univ_nonempty
  obtain ⟨B,a,c,t,y,ha,hc,_,_,he⟩ := normal_parameter p h (CurveMap.normal_smooth p) ⟨x,hx⟩
  haveI : Nonempty (Spec B) := ⟨sp y (IsLocalRing.closedPoint ℂ)⟩
  refine ⟨Spec B,a,sp (Polynomial.eval₂RingHom c t),ha,inferInstance,
    isIntegral_of_isOpenImmersion a,he,?_⟩
  rw [hc,lineMap,sp_comp]
  exact congrArg sp (by ext; simp)

theorem line_inclusion :
    ∃ j : line ⟶ Proj (projGrading ℂ 1), IsOpenImmersion j ∧
      j ≫ projectiveStructure ℂ 1 = lineMap := by
  let e := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
  haveI : IsIso (sp e.toRingHom) :=
    inferInstanceAs (IsIso (Spec.map e.toRingEquiv.toCommRingCatIso.hom))
  haveI := parameterChart_open ℂ (0 : Fin (1+1))
  refine ⟨sp e.toRingHom ≫ parameterChart ℂ 0,inferInstance,?_⟩
  rw [Category.assoc,parameterChart_over,Monic.Parameters.ground,sp_comp]
  exact congrArg sp e.toAlgHom.comp_algebraMap

theorem complete_chart (p : X ⟶ Spec CField) [SmoothOfRelativeDimension 1 p]
    [IsAffine X] [AlgebraicGeometry.IsIntegral X] (g : X ⟶ line) [Etale g]
    (hg : g ≫ lineMap = p) :
    ∃ (D : Scheme.{0}) (q : D ⟶ Spec CField) (j : X ⟶ D),
      IsOpenImmersion j ∧ j ≫ q = p ∧ AlgebraicGeometry.IsIntegral D ∧
      SmoothOfRelativeDimension 1 q ∧ ProjectiveOver q := by
  obtain ⟨i,hi,he⟩ := line_inclusion
  let r := projectiveStructure ℂ 1
  have hr : ProjectiveOver r := ⟨1,𝟙 _,inferInstance,Category.id_comp _⟩
  haveI := hr.proper r
  have h : (g ≫ i) ≫ r = p := by rw [Category.assoc,he,hg]
  haveI : SmoothOfRelativeDimension 1 ((g ≫ i) ≫ r) := h.symm ▸ ‹SmoothOfRelativeDimension 1 p›
  obtain ⟨D,j,b,hj,_,hb,hd,hs,hq⟩ := finish_chart r hr (g ≫ i) g
  exact ⟨D,b ≫ r,j,hj,by rw [← Category.assoc,hb,h],hd,hs,hq⟩

end
end ConjectureE.ComparisonTheory.Curve
