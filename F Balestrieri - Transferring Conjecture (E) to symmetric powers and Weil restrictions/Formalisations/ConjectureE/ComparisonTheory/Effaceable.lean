import ConjectureE.GeometricCohomology.DeRham.Variety

/-! # Étale local vanishing of singular classes with finite coefficients -/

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

/-- Local exactness needed for comparison through degree r. Each
positive-degree class becomes zero on an étale neighbourhood of each
scheme point. The affine chart may depend on the class and the point. -/
def Effaceable (p : X ⟶ Spec CField) (n r : ℕ) : Prop :=
  ∀ (U : X.Etale) [IsAffine U.left] (k : ℕ), 0 < k → k ≤ r →
    ∀ s : Singular (points (U.hom ≫ p)) (ZMod n) k, ∀ x : U.left,
      ∃ (V : X.Etale) (i : V ⟶ U) (_ : IsAffine V.left), x ∈ Set.range i.left ∧
        restrict (analyticMap i.left (show i.left ≫ U.hom ≫ p = V.hom ≫ p by
          rw [← Category.assoc, MorphismProperty.Over.w])) (ZMod n) k s = 0

theorem Effaceable.mono (h : Effaceable p n r) (hm : m ≤ r) : Effaceable p n m :=
  fun U _ k hk hkm => h U k hk (hkm.trans hm)

end
end ConjectureE.ComparisonTheory
