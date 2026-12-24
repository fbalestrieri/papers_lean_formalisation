import ConjectureE.ComparisonTheory.CurveBoundary
import ConjectureE.ComparisonTheory.CurveNormal

/-! # Étale uniformizers as local complex coordinates -/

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

variable {A : Type} [CommRing A] (c : ℂ →+* A) (t : A)

theorem scalar_over : sp (Polynomial.eval₂RingHom c t) ≫ lineMap = sp c := by
  rw [lineMap,sp_comp]
  exact congrArg sp (by ext; simp)

def scalar : Pt (sp c) → ℂ :=
  linePoints.symm ∘ overMap _ (scalar_over c t)

theorem scalar_eq (x : Pt (sp c)) (d : A →+* ℂ) (hx : morphism x = sp d) :
    scalar c t x = d t := by
  have he : linePoints (scalar c t x) = overMap _ (scalar_over c t) x :=
    linePoints.apply_symm_apply _
  have h := congrArg morphism he
  rw [line_morphism] at h
  change _ = morphism x ≫ sp (Polynomial.eval₂RingHom c t) at h
  rw [hx,sp_comp] at h
  simpa using DFunLike.congr_fun (sp_inj h) Polynomial.X

theorem scalar_local [Etale (sp (Polynomial.eval₂RingHom c t))] :
    IsLocalHomeomorph (scalar c t) := by
  haveI := line_smooth
  have h {Y : Scheme.{0}} {q : Y ⟶ Spec CField} (g : Y ⟶ line) [Etale g]
      (hg : g ≫ lineMap = q) : IsLocalHomeomorph (overMap g hg) := by
    subst q
    exact Comparison.etale_local g _
  exact linePoints.symm.isLocalHomeomorph.comp (h _ (scalar_over c t))

theorem open_chart {B : Type} [TopologicalSpace B] (f : Pt (sp c) → B) (hf : IsOpenEmbedding f)
    [Etale (sp (Polynomial.eval₂RingHom c t))] (x : Pt (sp c)) (hx : scalar c t x = 0) :
    ∃ (D : OpenPartialHomeomorph B ℂ), f x ∈ D.source ∧ D (f x) = 0 ∧
      (∀ y : Pt (sp c), D (f y) = scalar c t y) ∧ ∃ a : A →+* ℂ, a t ≠ 0 := by
  haveI : Nonempty (Pt (sp c)) := ⟨x⟩
  let e := IsOpenEmbedding.toOpenPartialHomeomorph f hf
  have hsource : e.source = Set.univ := IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
  have he (y : Pt (sp c)) : e.symm (f y) = y := e.left_inv (hsource.symm ▸ Set.mem_univ _)
  have hl := scalar_local c t
  obtain ⟨F,hF,h⟩ := hl x
  let D := e.symm.trans F
  have hD (y : Pt (sp c)) : D (f y) = scalar c t y := by
    rw [show D (f y) = F (e.symm (f y)) from rfl,he,← h]
  refine ⟨D,⟨e.map_source (hsource.symm ▸ Set.mem_univ _),?_⟩,(hD x).trans hx,hD,?_⟩
  · change e.symm (f x) ∈ F.source
    rwa [he]
  have hm : Set.range (scalar c t) ∈ 𝓝[≠] (0 : ℂ) :=
    mem_nhdsWithin_of_mem_nhds (hl.isOpenMap.isOpen_range.mem_nhds ⟨x,hx⟩)
  obtain ⟨_,⟨y,rfl⟩,hne⟩ := Filter.nonempty_of_mem (inter_mem hm self_mem_nhdsWithin)
  obtain ⟨a,ha⟩ := sp_surjective (morphism y)
  exact ⟨a,by rw [← scalar_eq c t y a ha.symm]; exact hne⟩

theorem chart_regular (p : X ⟶ Spec CField) [SmoothOfRelativeDimension 1 p]
    [AlgebraicGeometry.IsIntegral X] (x : Pt p) :
    ∃ (B : CommRingCat.{0}) (a : Spec B ⟶ X) (c : ℂ →+* B) (t : B)
      (D : OpenPartialHomeomorph (Pt p) ℂ),
      IsOpenImmersion a ∧ ∃ h : a ≫ p = sp c, x ∈ D.source ∧ D x = 0 ∧
        (∀ y : Pt (sp c), D (overMap a h y) = scalar c t y) ∧ ∃ u : B →+* ℂ, u t ≠ 0 := by
  haveI := SmoothOfRelativeDimension.smooth 1 p
  have hd : topologicalKrullDim X = 1 := by simpa using SmoothDimension.field_dimension (n := 1) p
  obtain ⟨B,a,c,t,y,ha,hc,he,ht,h⟩ := normal_parameter p hd (CurveMap.normal_smooth p) x
  let z : Pt (sp c) := ⟨sp y,by
    change sp y ≫ sp c = sp (algebraMap ℂ ℂ)
    rw [← hc,← Category.assoc,← he,pt_over]⟩
  have hz : scalar c t z = 0 := (scalar_eq c t z y rfl).trans ht
  have hz' : overMap a hc z = x := Subtype.ext he.symm
  obtain ⟨D,h₁,h₂,H⟩ := open_chart c t (overMap a hc) (open_embedding_over a hc) z hz
  exact ⟨B,a,c,t,D,ha,hc,hz' ▸ h₁,hz' ▸ h₂,H⟩

end
end ConjectureE.ComparisonTheory.Curve
