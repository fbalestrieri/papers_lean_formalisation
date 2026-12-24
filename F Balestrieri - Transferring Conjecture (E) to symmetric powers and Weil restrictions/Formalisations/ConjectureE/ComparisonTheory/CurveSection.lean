import ConjectureE.ComparisonTheory.CurveSplit
import ConjectureE.ComparisonTheory.CurveKummer
import ConjectureE.GeometricCohomology.DeRham.Variety
import ConjectureE.GeometricCohomology.Restriction.ChartValues

/-! # A root on one étale neighbourhood of a smooth projective scheme -/

namespace ConjectureE.ComparisonTheory.Curve
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 500000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicTopology Topology Filter
open ConjectureE.GeometricCohomology Node Node.Cohomology Node.Excision Node.Subdivision Lefschetz
open scoped Simplicial unitInterval
attribute [local instance high] Submodule.module Submodule.Quotient.module

open AlgebraicGeometry CategoryTheory.Limits ConjectureEGeometry
open ComplexPoints AuxiliaryTopology Hypersurface
open Jet.Analytification Lefschetz.Analytic

variable {X Y S T U V W : Scheme.{0}} {p : X ⟶ Spec CField}
    {q : Y ⟶ Spec CField} {m n : ℕ}

open Cartan CategoryTheory.Limits ProjectiveSpace AuxiliaryProduct Monic.Parameters
attribute [local instance] MvPolynomial.gradedAlgebra
variable {j : X ⟶ Proj (projGrading ℂ n)}
    {hj : j ≫ projectiveStructure ℂ n = p}
    {L : Line (arcs p) (Pt p)} {e : ℕ} [NeZero e]

theorem affine_function {A : Type} [CommRing A] {q : Spec (.of A) ⟶ Spec CField}
    (c : ℂ →+* A) (hc : q = sp c) (t : A) :
    ∃ v : Pt q → ℂ, Continuous v ∧ ∀ x : Pt q, ∃ d : A →+* ℂ, morphism x = sp d ∧ v x = d t := by
  letI : Algebra ℂ A := c.toAlgebra
  have he : (𝟙 _) ≫ q = sp (algebraMap ℂ A) := (Category.id_comp _).trans hc
  let f : (A →ₐ[ℂ] ℂ) ≃ₜ Pt q :=
    (point_embedding (𝟙 _) he).isEmbedding.toHomeomorph.trans
      ((Homeomorph.setCongr (Set.range_eq_univ.mpr (affine_point_equiv q hc))).trans
        (Homeomorph.Set.univ _))
  refine ⟨fun x => f.symm x t,(eval_continuous _).comp f.symm.continuous,fun x =>
    ⟨(f.symm x).toRingHom,?_,rfl⟩⟩
  exact (congrArg morphism (f.apply_symm_apply x).symm).trans (Category.comp_id _)

theorem split_chart {A : Type} [CommRing A] [Algebra ℂ A]
    {a : Spec (.of A) ⟶ X} [IsOpenImmersion a]
    (ha : a ≫ p = sp (algebraMap ℂ A)) (l : Fin (n+1)) (v : Fin (n+1) → A)
    (hv : v l = 1) (he : a ≫ j = affinePoint (algebraMap ℂ A) v l hv)
    (E : Equation hj L e) (x : A →ₐ[ℂ] ℂ)
    (hP : value hj l E.P (point a ha x) ≠ 0)
    (hQ : value hj l E.Q (point a ha x) ≠ 0) :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X), Etale f ∧ Nonempty Y ∧
      SplitAlong L e (analyticMap f (show f ≫ p = f ≫ p from rfl)) := by
  have hl := normalized_patch ha he hj x
  rw [value_chart hl he (e := x.toRingHom) rfl] at hP hQ
  let u := MvPolynomial.eval₂Hom (algebraMap ℂ A) v
  obtain ⟨B,b,t,y,hb,_,h₁,h₂,eq⟩ :=
    root_fraction (algebraMap ℂ A) x.toRingHom (u E.P) (u E.Q) hP hQ (NeZero.pos e)
  let f := sp b ≫ a
  refine ⟨Spec B,f,inferInstance,⟨sp y (IsLocalRing.closedPoint ℂ)⟩,?_⟩
  have hf : f ≫ p = sp (b.comp (algebraMap ℂ A)) := by
    unfold f
    rw [Category.assoc,ha,sp_comp]
  obtain ⟨w,hw,hw'⟩ := affine_function _ hf t
  let F : points (f ≫ p) ⟶ points p := analyticMap f rfl
  have H (z : Pt (f ≫ p)) :
      F z ∈ patch hj l ∧ value hj l E.P (F z) ≠ 0 ∧ w z ≠ 0 ∧
      value hj l E.P (F z) * w z ^ e = value hj l E.Q (F z) := by
    obtain ⟨d,hd,hd'⟩ := hw' z
    have H₁ : morphism (F z) = sp (d.comp b) ≫ a := by
      change morphism z ≫ sp b ≫ a = _
      rw [hd,← Category.assoc,sp_comp]
    have H₂ : (d.comp b).comp (algebraMap ℂ A) = algebraMap ℂ ℂ := by
      apply sp_inj
      rw [← sp_comp,← ha,← Category.assoc,← H₁,pt_over]
    let r : A →ₐ[ℂ] ℂ := ⟨d.comp b,DFunLike.congr_fun H₂⟩
    have hl' : F z ∈ patch hj l :=
      (show point a ha r = F z from Subtype.ext H₁.symm) ▸ normalized_patch ha he hj r
    rw [value_chart hl' he H₁,value_chart hl' he H₁,hd']
    refine ⟨hl',(h₁.map d).ne_zero,(h₂.map d).ne_zero,?_⟩
    simpa only [map_mul,map_pow] using congrArg d eq
  exact split_of_root F E l (fun z => (H z).1) (fun z => (H z).2.1) w hw
    (fun z => (H z).2.2.1) (fun z => (H z).2.2.2)

theorem split_generic [SmoothOfRelativeDimension m p] [IsClosedImmersion j]
    [IsProper p] [AlgebraicGeometry.IsIntegral X] (hj : j ≫ projectiveStructure ℂ n = p)
    (h : Roots L e) :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X), Etale f ∧ Nonempty Y ∧
      SplitAlong L e (analyticMap f (show f ≫ p = f ≫ p from rfl)) := by
  haveI := SmoothOfRelativeDimension.smooth m p
  haveI := Connected.path_connected p
  obtain ⟨E⟩ := equation hj m h
  obtain ⟨l,y,hy,hQ⟩ := E.nonzeroQ
  obtain ⟨z,hP,hQ',hz⟩ := ((fresh_value m E.hP E.nonzeroP hy).and_eventually
    (((value_hol hj l E.Q y hy).cont.eventually_ne hQ).and ((patch_open hj l).eventually_mem hy))).exists
  obtain ⟨A,a,c,v,hv,ha,hs,hc,he,_⟩ := normalized_chart (m := m) hz
  letI : Algebra ℂ A := c.toAlgebra
  obtain ⟨x,hx⟩ := point_morphism (A := A) a hc z hs
  rw [← hx] at hP hQ'
  exact split_chart hc l v hv he E x hP hQ'

theorem projective_character [SmoothOfRelativeDimension m p] [IsClosedImmersion j]
    [IsProper p] [AlgebraicGeometry.IsIntegral X] (hj : j ≫ projectiveStructure ℂ n = p)
    (a : Singular (points p) (ZMod e) 1) :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X), Etale f ∧ Nonempty Y ∧
      restrict (analyticMap f (show f ≫ p = f ≫ p from rfl)) (ZMod e) 1 a = 0 := by
  haveI := Connected.smooth_contractible p m
  obtain ⟨L,hL,h⟩ := phase_line p a
  obtain ⟨Y,f,hf,hy,hs⟩ := split_generic (m := m) hj hL
  exact ⟨Y,f,hf,hy,h _ hs⟩

end
end ConjectureE.ComparisonTheory.Curve
