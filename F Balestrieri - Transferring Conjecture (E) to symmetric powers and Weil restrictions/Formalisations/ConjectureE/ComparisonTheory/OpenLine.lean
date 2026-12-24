import ConjectureE.ComparisonTheory.ProjectionTest
import ConjectureE.ComparisonTheory.PointedStage

/-! # Relative curves finite étale over the complement of a finite étale divisor -/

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

open Infinitesimal SheafLift
variable {k : Type} [Field k] {B : Scheme.{0}}

abbrev line (k : Type) [Field k] : space (Polynomial k) ⟶ space k :=
  spec (algebraMap k (Polynomial k))

/-- A relative affine curve in a form adapted to analytic local
triviality. The omitted divisor can be empty, and the number of
sheets of the covering is not fixed in advance. -/
structure OpenLine (p : B ⟶ space k) (f : X ⟶ B) where
  A : Scheme.{0}
  a : A ⟶ B
  v : A ⟶ space (Polynomial k)
  cart : IsPullback a v p (line k)
  Z : Scheme.{0}
  z : Z ⟶ A
  [closed : IsClosedImmersion z]
  [points : IsFinite (z ≫ a)]
  [simple : Etale (z ≫ a)]
  U : Scheme.{0}
  j : U ⟶ A
  [isOpen : IsOpenImmersion j]
  complement : Set.range j = (Set.range z)ᶜ
  w : X ⟶ U
  [cover : IsFinite w]
  [unramified : Etale w]
  eq : w ≫ j ≫ a = f

attribute [instance] OpenLine.closed OpenLine.points OpenLine.simple OpenLine.isOpen
  OpenLine.cover OpenLine.unramified

end
end ConjectureE.ComparisonTheory
