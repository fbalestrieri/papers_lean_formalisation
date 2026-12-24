import ConjectureE.GeometricCohomology.CompareComponents
import ConjectureE.ComparisonTheory.CurveFinite

/-! # Passage to an integral affine open in a smooth scheme -/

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

attribute [local instance] MvPolynomial.gradedAlgebra

theorem integral_open (p : X ⟶ Spec CField) [Smooth p] [Nonempty X] :
    ∃ (Y : Scheme.{0}) (j : Y ⟶ X), IsOpenImmersion j ∧
      IsAffine Y ∧ AlgebraicGeometry.IsIntegral Y := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨V,_,hV,_⟩ := Comparison.component p (X.fromSpecResidueField x)
  obtain ⟨v⟩ := (inferInstance : Nonempty V.toScheme)
  obtain ⟨R,j,hj,⟨y,_⟩,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show v ∈ (⊤ : V.toScheme.Opens) from trivial)
  haveI : Nonempty (Spec R) := ⟨y⟩
  exact ⟨Spec R,j ≫ V.ι,inferInstance,inferInstance,isIntegral_of_isOpenImmersion j⟩

theorem affine_refine (p : X ⟶ Spec CField) [Smooth p]
    (f : Y ⟶ X) [Etale f] [Nonempty Y] :
    ∃ (Z : Scheme.{0}) (g : Z ⟶ Y), IsOpenImmersion g ∧
      IsAffine Z ∧ AlgebraicGeometry.IsIntegral Z :=
  integral_open (f ≫ p)

theorem projective_kill [SmoothOfRelativeDimension m p]
    [IsProper p] [AlgebraicGeometry.IsIntegral X]
    {j : X ⟶ Proj (AuxiliaryProduct.projGrading ℂ n)}
    [IsClosedImmersion j] (hj : j ≫ AuxiliaryProduct.projectiveStructure ℂ n = p)
    (e : ℕ) [NeZero e] :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X), Etale f ∧ IsAffine Y ∧ AlgebraicGeometry.IsIntegral Y ∧
      ∀ a : Singular (points p) (ZMod e) 1,
        restrict (analyticMap f (show f ≫ p = f ≫ p from rfl)) (ZMod e) 1 a = 0 := by
  haveI := SmoothOfRelativeDimension.smooth m p
  obtain ⟨Y,f,hf,hy,h⟩ := projective_all (m := m) hj e
  obtain ⟨Z,g,hg,hz,hz'⟩ := affine_refine p f
  exact ⟨Z,g ≫ f,inferInstance,hz,hz',fun a => zero_further g rfl (h a)⟩

end
end ConjectureE.ComparisonTheory.Curve
