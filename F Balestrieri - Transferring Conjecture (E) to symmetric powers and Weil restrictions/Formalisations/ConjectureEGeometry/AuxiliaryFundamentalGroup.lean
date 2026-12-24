import ConjectureEGeometry.ComplexPoints
import Mathlib.Topology.Homotopy.Lifting

/-! # Complex points over a fixed embedding

Fixing an embedding of the ground field in ℂ selects a subspace of the complex
points. Morphisms over the ground field induce continuous maps on these
subspaces.
-/

open AlgebraicGeometry CategoryTheory
open unitInterval

namespace ConjectureEGeometry.AuxiliaryTopology
noncomputable section
universe u v
variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

/-! ## The induced map on complex points -/

/-- The subspace of complex points over the specified embedding. -/
abbrev PointsAt {k : Type} [Field k] {Y : Scheme} (s : Y ⟶ Spec (.of k)) (embedding : k →+* ℂ) :=
  {z : ComplexPoints.Points Y // (ComplexPoints.map s) z = Spec.map (CommRingCat.ofHom embedding)}

/-- The analytic map over the fixed complex embedding induced by a morphism over k. -/
def pointsAtMap {k : Type} [Field k] {V Y : Scheme} (f : V ⟶ Y)
    (s : Y ⟶ Spec (.of k)) (embedding : k →+* ℂ) : C(PointsAt (f ≫ s) embedding, PointsAt s embedding) where
  toFun x := ⟨ComplexPoints.map f x.1, by
    change (x.1 ≫ f) ≫ s = _
    rw [Category.assoc]; exact x.2⟩
  continuous_toFun := ((ComplexPoints.map f).continuous.comp continuous_subtype_val).subtype_mk _

end
end ConjectureEGeometry.AuxiliaryTopology
