import ConjectureE.ComparisonTheory.UniversalFibre
import ConjectureE.ComparisonTheory.OpenLineDescent
import ConjectureE.ComparisonTheory.CurveKill

/-! # Killing all degree-one characters of a specified smooth curve fibre -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.ComplexPoints

namespace ConjectureE.ComparisonTheory
open GeometricCohomology GeometricCohomology.Node GeometricCohomology.Node.Cohomology GeometricCohomology.Jet.Analytification GeometricCohomology.Lefschetz.Analytic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 760000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {m n r : ℕ}

open Curves Infinitesimal SheafLift
variable {B D E F Z W L : Scheme.{0}} {k : ℕ}

open SmoothDimension

theorem fibre_kill (p : X ⟶ Spec CField) [Nonempty X] [SmoothOfRelativeDimension 1 p]
    (hn : 0 < n) :
    ∃ (W : Scheme.{0}) (w : W ⟶ X), Etale w ∧ IsAffine W ∧ IsIntegral W ∧
      ∀ a : Singular (points p) (ZMod n) 1,
        restrict (analyticMap w (show w ≫ p = w ≫ p from rfl)) (ZMod n) 1 a = 0 := by
  haveI := SmoothOfRelativeDimension.smooth 1 p
  obtain ⟨A,hA,i,hi,-⟩ := integral_chart p (Classical.arbitrary X)
  haveI : IsIntegral (Spec A) := (affine_isIntegral_iff _).mpr hA
  haveI : SmoothOfRelativeDimension 1 (i ≫ p) := smoothOfRelativeDimension_comp 0 1 i p
  obtain ⟨W,w,hw,hW,hw',he⟩ := Curve.kill_one (i ≫ p) n hn
  refine ⟨W,w ≫ i,inferInstance,hW,hw',?_⟩
  intro a
  rw [← Curve.over_comp (show i ≫ p = i ≫ p from rfl) (Category.assoc w i p).symm rfl rfl,
    restrict_comp]
  exact Curve.zero_further (𝟙 W) (Category.id_comp w) (he _)

theorem curve_descent [IsAffine X] [IsIntegral X] {p : B ⟶ Spec CField} [IsAffine B]
    [IsIntegral B] [Smooth p] {f : X ⟶ B} (H : OpenLine p f)
    (hn : 0 < n) (hk : 0 < k) (hk' : k ≤ 2)
    (u : Singular (points (f ≫ p)) (ZMod n) k) :
    ∃ (E : Scheme.{0}) (_ : IsAffine E) (_ : IsIntegral E) (h : E ⟶ B) (_ : Etale h)
      (Z : Scheme.{0}) (g : Z ⟶ X) (_ : Etale g) (q : Z ⟶ E) (s : E ⟶ Z)
      (_ : s ≫ q = 𝟙 E) (eq : g ≫ f = q ≫ h) (t : Singular (points (h ≫ p)) (ZMod n) k),
      restrict (analyticMap g (LineBundle.assoc_over p eq)) (ZMod n) k u =
        restrict (analyticMap q (p := h ≫ p) rfl) (ZMod n) k t := by
  obtain ⟨y,hy,F,_,r,b,J,h⟩ := universal_fibre H
  haveI : SmoothOfRelativeDimension 1 b := MorphismProperty.of_isPullback J (family_dimension H)
  obtain ⟨W,w,hw,ha,hi,hw'⟩ := fibre_kill b hn
  obtain ⟨R⟩ := h w
  haveI := isIntegral_of_isOpenImmersion R.j
  have hc : R.c ≫ R.h ≫ p = 𝟙 _ := by rw [← Category.assoc,R.hc,hy]
  have H' : IsPullback r b f (R.c ≫ R.h) := by rw [R.hc];exact J
  obtain ⟨t,ht⟩ := LineBundle.descends H R.chart R.eq R.section_eq hc H' R.fibre
    (R.j ≫ w) R.fst R.snd (K := ZMod n) (fun a => Curve.zero_further R.j rfl (hw' a)) hk hk' u
  exact ⟨R.E,inferInstance,inferInstance,R.h,inferInstance,R.Z,R.g,inferInstance,
    R.q,R.s,R.section_eq,R.eq,t,ht⟩

end
end ConjectureE.ComparisonTheory
