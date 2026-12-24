import ConjectureE.ComparisonTheory.CurveExtension
import ConjectureE.ComparisonTheory.CurveCompletion

/-! # A single affine étale neighbourhood killing all characters of a smooth complex curve -/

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

theorem killed_via_extension (p : X ⟶ Spec CField)
    (q : S ⟶ Spec CField) [AlgebraicGeometry.IsIntegral S] [SmoothOfRelativeDimension 1 q]
    (hq : ProjectiveOver q) (f : T ⟶ X) [Etale f] [Nonempty T]
    (j : T ⟶ S) [IsOpenImmersion j] (hf : f ≫ p = j ≫ q) [NeZero n]
    (h : ∀ a : Singular (points p) (ZMod n) 1, ∃ b : Singular (points q) (ZMod n) 1,
      restrict (analyticMap j (show j ≫ q = j ≫ q from rfl)) (ZMod n) 1 b =
        restrict (analyticMap f hf) (ZMod n) 1 a) :
    ∃ (Y : Scheme.{0}) (w : Y ⟶ X), Etale w ∧ Nonempty Y ∧
      ∀ a : Singular (points p) (ZMod n) 1,
        restrict (analyticMap w (show w ≫ p = w ≫ p from rfl)) (ZMod n) 1 a = 0 := by
  haveI := hq.proper q
  obtain ⟨d,k,hk,e⟩ := hq
  obtain ⟨Z,g,hg,_,hz,H⟩ := projective_kill (m := 1) e n
  let u := pullback.fst j g
  let v := pullback.snd j g
  refine ⟨_,u ≫ f,inferInstance,common_point j g,?_⟩
  intro a
  obtain ⟨b,hb⟩ := h a
  have hu : u ≫ j ≫ q = (u ≫ f) ≫ p := by rw [Category.assoc,hf]
  have hw : (u ≫ j) ≫ q = (u ≫ f) ≫ p := (Category.assoc ..).trans hu
  rw [← over_comp hf hu rfl rfl,restrict_comp,← hb,← restrict_comp,
    over_comp rfl hu hw rfl]
  exact zero_further v pullback.condition.symm (H b)

theorem kill_chart (p : X ⟶ Spec CField) [SmoothOfRelativeDimension 1 p]
    [IsAffine X] [AlgebraicGeometry.IsIntegral X] (g : X ⟶ line) [Etale g]
    (hg : g ≫ lineMap = p) (hn : 0 < n) :
    ∃ (Y : Scheme.{0}) (w : Y ⟶ X), Etale w ∧ Nonempty Y ∧
      ∀ a : Singular (points p) (ZMod n) 1,
        restrict (analyticMap w (show w ≫ p = w ≫ p from rfl)) (ZMod n) 1 a = 0 := by
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨D,q,i,hi,he,hd,hs,hq⟩ := complete_chart p g hg
  haveI := hq.proper q
  clear hg
  subst p
  obtain ⟨T,f,hf,ht,ht',h⟩ := power_cover q i hn
  haveI : SmoothOfRelativeDimension 1 ((f ≫ i) ≫ q) :=
    smoothOfRelativeDimension_comp 0 1 (f ≫ i) q
  obtain ⟨S,j,b,hj,hb,he,hs,hs',hb'⟩ := finish_chart q hq (f ≫ i) (f ≫ g)
  have hc : f ≫ i ≫ q = j ≫ b ≫ q := by rw [← Category.assoc,← he,Category.assoc]
  exact killed_via_extension (i ≫ q) (b ≫ q) hb' f j hc
    (extends_on_model q hq i f j b hb' he hn h)

/-- For any smooth integral complex curve, one nonempty affine étale
neighbourhood of its generic point kills all degree-one classes with
the specified finite cyclic coefficients. -/
theorem kill_one (p : X ⟶ Spec CField)
    [AlgebraicGeometry.IsIntegral X] [SmoothOfRelativeDimension 1 p]
    (n : ℕ) (hn : 0 < n) :
    ∃ (W : Scheme.{0}) (w : W ⟶ X), Etale w ∧ IsAffine W ∧ AlgebraicGeometry.IsIntegral W ∧
      ∀ a : Singular (points p) (ZMod n) 1,
        restrict (analyticMap w (show w ≫ p = w ≫ p from rfl)) (ZMod n) 1 a = 0 := by
  obtain ⟨Y,i,g,hi,hy,hy',hg,he⟩ := affine_chart p
  haveI : SmoothOfRelativeDimension 1 (i ≫ p) := smoothOfRelativeDimension_comp 0 1 i p
  haveI := SmoothOfRelativeDimension.smooth 1 p
  obtain ⟨T,f,hf,ht,h⟩ := kill_chart (i ≫ p) g he hn
  obtain ⟨W,j,hj,hw,hw'⟩ := affine_refine (i ≫ p) f
  refine ⟨W,j ≫ f ≫ i,inferInstance,hw,hw',?_⟩
  intro a
  have hc : f ≫ i ≫ p = (f ≫ i) ≫ p := (Category.assoc ..).symm
  have H : restrict (analyticMap (f ≫ i) (show (f ≫ i) ≫ p = f ≫ i ≫ p from Category.assoc ..))
      (ZMod n) 1 a = 0 := by
    rw [← over_comp (show i ≫ p = i ≫ p from rfl) (show f ≫ i ≫ p = f ≫ i ≫ p from rfl)
      hc.symm rfl,restrict_comp]
    exact h _
  exact zero_further j rfl H

end
end ConjectureE.ComparisonTheory.Curve
