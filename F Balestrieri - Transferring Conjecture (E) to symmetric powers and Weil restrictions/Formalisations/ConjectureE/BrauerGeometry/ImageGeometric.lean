import ConjectureE.BrauerGeometry.ImageCriterion
import ConjectureE.SpreadCover.ConstantCovers

/-! # Geometric and split fibres of descended projective spaces -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.AuxiliaryProduct

namespace ConjectureE.BrauerGeometry.Image
open ProjectiveSpace
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k K : Type} [Field k] [Field K]
    {U V W X Y Z : Scheme.{0}} {p : Y ⟶ Spec (.of k)}
    {q : U ⟶ Spec (.of k)} {r : V ⟶ Spec (.of k)} {m d n : ℕ}

variable (j : X ⟶ overP p d) (y : Spec (.of K) ⟶ Y)
    (e : Proj (projGrading K m) ⟶ Proj (projGrading K d))
    [IsClosedImmersion j] [Smooth (j ≫ first p d)] [IsClosedImmersion e]
    (he : e ≫ projectiveStructure K d = projectiveStructure K m)

include he in
/-- It suffices to compare the geometric points using one lift after a
nonempty locally finite type extension, for instance a finite Galois field. -/
theorem split_of_extension {C : Chart p m d} (hC : C.Realizes j)
    (t : Z ⟶ Spec (.of K)) [LocallyOfFiniteType t] [Nonempty Z]
    (u : Z ⟶ C.U) (hu : u ≫ C.i = t ≫ y)
    (h : ∀ (L : Type) [Field L] [IsAlgClosed L] (a : Spec (.of L) ⟶ Z),
      C.Matches y e (a ≫ t) (a ≫ u)) :
    Nonempty (Over.mk (projectiveStructure K m) ≅ Over.mk (pullback.fst y (j ≫ first p d))) := by
  apply split_of_fixed_chart j y e he hC
  intro L _ _ s
  obtain ⟨a,rfl⟩ := SpreadCover.field_point t s
  exact ⟨a ≫ u,by rw [Category.assoc,hu,Category.assoc],h L a⟩

end
end ConjectureE.BrauerGeometry.Image
