import ConjectureE.BrauerGeometry.PicardSurface
import ConjectureE.DivisionTheory.DescentComplex
import ConjectureE.GeometricCohomology.SurfaceFibres
import ConjectureE.GeometricCohomology.CompleteIntersectionFlag
import ConjectureE.GeometricCohomology.Restriction.IntegralSection

/-! # Picard groups of the complex complete intersection members -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.BrauerGeometry.Picard
open Infinitesimal SheafLift SheafLift.RootTrace
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ComplexPoints
open ConjectureEGeometry.ZeroCycles ConjectureEGeometry.AuxiliaryProduct
open Hypersurface ProjectiveSpace ProjectiveSpace.Equations SmoothDimension
open GeometricCohomology GeometricCohomology.Node.Cohomology GeometricCohomology.Lefschetz.Analytic
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 890000
set_option maxRecDepth 3500

variable {X Y S T V U D : Scheme.{0}} {k K : Type} [Field k] [Field K]
    {n d r : ℕ} {p : X ⟶ space k} {j : X ⟶ Proj (projGrading k n)}
    {i : D ⟶ X} {Q : Fin (r+1) → MvPolynomial (Fin (n+1)) k}

theorem complex_characters [CharZero k] [IsAlgClosed k]
    [Smooth p] [IsProper p] (c : k →+* ℂ)
    (h₁ : ∀ l : ℕ, l.Prime → Subsingleton (H X l 1)) (l : ℕ) (hl : l.Prime) :
    Subsingleton (Singular (points (pullback.snd p (sp c))) (ZMod l) 1) := by
  haveI : NeZero l := ⟨hl.ne_zero⟩
  haveI := h₁ l hl
  haveI := (DivisionTheory.complex_one (IsPullback.of_hasPullback p (sp c)) hl.pos).2.subsingleton
  exact (ComparisonTheory.betti_iso (pullback.snd p (sp c)) l 1 (by decide)).2.subsingleton

open GeometricCohomology.Jet.Analytification

theorem finite_intersection
    {p : X ⟶ Spec CField} {j : X ⟶ Proj (projGrading ℂ n)}
    {F : Fin r → MvPolynomial (Fin (n+1)) ℂ}
    [IsClosedImmersion j] [IsClosedImmersion i] [GeometricallyIntegral p]
    [IsProper p] [SmoothOfRelativeDimension (2+r) p] [SmoothOfRelativeDimension 2 (i ≫ p)]
    (hp : Variety (i ≫ p)) (hj : j ≫ projectiveStructure ℂ n = p)
    (hr : 0 < r) (hd : 0 < d) (hF : ∀ l, (F l).IsHomogeneous d)
    (H : ZeroScheme i j p F)
    (h₁ : ∀ l : ℕ, l.Prime → Subsingleton (Singular (points p) (ZMod l) 1))
    (hf : SurfaceFinite) : Module.Finite ℤ (Pic.H D) := by
  obtain ⟨F',h⟩ := H.flag hj hF hd (show 1 ≤ 2 by decide) hr
  have hi : (i ≫ j) ≫ projectiveStructure ℂ n = i ≫ p := by rw [Category.assoc,hj]
  haveI := compact (i ≫ j) hi
  haveI := hausdorff (i ≫ j) hi
  have m := (flag_restriction h hj rfl (le_refl 2) hd).surface (atlas_surface _) h₁
  exact hf (i ≫ p) hp (m.2.2.1 ℝ)

variable [CharZero k] [IsAlgClosed k] [IsClosedImmersion j] [IsClosedImmersion i]
    [IsProper p] [GeometricallyIntegral p] [SmoothOfRelativeDimension (r+2) p]
    (hj : j ≫ projectiveStructure k n = p) (hd : 0 < d)
    (F₀ : GeometricCohomology.Flag j p d 1 i Q) (A : ProjectiveGraph j p Q)

include hj hd F₀ in
theorem finite_member (hr : 0 < r)
    (h₁ : ∀ l : ℕ, l.Prime → Subsingleton (H X l 1))
    (hf : SurfaceFinite) {t : Spec CField ⟶ Proj (projGrading k r)}
    {w : Y ⟶ A.Z} {q : Y ⟶ Spec CField}
    (sq : IsPullback w q A.f t) [Smooth q] :
    Module.Finite ℤ (Pic.H Y) := by
  haveI := F₀.integral
  haveI := F₀.smooth
  obtain ⟨_,h₂,hV⟩ := A.smooth_surface hj F₀.zero F₀.homogeneous hd sq
  obtain ⟨_,_,_,a,s,l,_,ht,J,_,_,hJ,_,hF,hZ,_⟩ :=
    A.fibre_surface hj F₀.zero F₀.homogeneous hd sq
  haveI : SmoothOfRelativeDimension (2+r) (pullback.snd p (sp a)) := by
    rw [add_comm]
    exact dimension_on_pullback (.of_hasPullback p (sp a)) inferInstance
  haveI : SmoothOfRelativeDimension 2 (A.fibreIn sq ht ≫ pullback.snd p (sp a)) := by
    rw [A.fibreIn_over]
    exact h₂
  haveI := SmoothOfRelativeDimension.smooth (r+2) p
  apply finite_intersection _ hJ hr hd hF hZ (complex_characters (p := p) a h₁) hf
  rwa [A.fibreIn_over]

end
end ConjectureE.BrauerGeometry.Picard
