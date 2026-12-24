import ConjectureE.ComparisonTheory.Effaceable

/-! # A finite projection test for étale-local effacement -/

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

open Hypersurface

/-- The extra sheets over the chosen point already lie in the range
of an étale map killing the given class. -/
def ProjectionTest : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    (m : ℕ) (u : Fin m → A), (MvPolynomial.aeval (R := ℂ) u).toRingHom.Etale →
    ∀ (x : Spec (.of A)), IsClosed ({x} : Set (Spec (.of A))) →
    ∀ {W : Scheme.{0}} (w : W ⟶ Spec (.of A)) [Etale w] [IsAffine W] [Nonempty W],
    ∃ (B : Scheme.{0}) (p : B ⟶ Spec CField) (_ : Smooth p)
      (_ : AlgebraicGeometry.IsIntegral B) (_ : IsAffine B)
      (_ : ContractibleSpace (Pt p)) (π : Spec (.of A) ⟶ B) (_ : IsFinite π)
      (_ : Surjective π), π ≫ p = sp (algebraMap ℂ A) ∧
        (∃ (V : B.Opens) (_ : π x ∈ V), Etale (pullback.snd π V.ι)) ∧
        ∀ z, π z = π x → z ≠ x → z ∈ Set.range w

/-- Generic version of étale-local effacement, with one nonempty
étale chart that may depend on the class. -/
def GenericEffacement (n r : ℕ) : Prop :=
  ∀ {X : Scheme.{0}} (p : X ⟶ Spec CField) [Smooth p] [IsAffine X]
    [AlgebraicGeometry.IsIntegral X] (k : ℕ), 0 < k → k ≤ r →
    ∀ s : Singular (points p) (ZMod n) k, ∃ (W : Scheme.{0}) (w : W ⟶ X)
      (_ : Etale w) (_ : IsAffine W) (_ : Nonempty W),
      restrict (analyticMap w (show w ≫ p = w ≫ p from rfl)) (ZMod n) k s = 0

end
end ConjectureE.ComparisonTheory
