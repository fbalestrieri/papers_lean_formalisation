import ConjectureE.ProjectiveSpace.PolynomialCharts

/-! # Relative projective spaces and changes of base -/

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

/-- The projective space viewed over the given base scheme. -/
abbrev overP (p : Y ⟶ Spec (.of k)) (n : ℕ) :=
  pullback p (projectiveStructure k n)

abbrev first (p : Y ⟶ Spec (.of k)) (n : ℕ) : overP p n ⟶ Y :=
  pullback.fst p (projectiveStructure k n)

abbrev second (p : Y ⟶ Spec (.of k)) (n : ℕ) : overP p n ⟶ Proj (projGrading k n) :=
  pullback.snd p (projectiveStructure k n)

theorem overP_square (p : Y ⟶ Spec (.of k)) (n : ℕ) :
    IsPullback (first p n) (second p n) p (projectiveStructure k n) :=
  IsPullback.of_hasPullback ..

theorem first_smooth (p : Y ⟶ Spec (.of k)) (n : ℕ) : Smooth (first p n) :=
  MorphismProperty.of_isPullback (overP_square p n).flip (ProjectiveSpace.smooth k n)

variable (i : U ⟶ Y) (hi : i ≫ p = q) (n : ℕ)

def change (i : U ⟶ Y) (hi : i ≫ p = q) (n : ℕ) : overP q n ⟶ overP p n :=
  pullback.lift (first q n ≫ i) (second q n)
    (by rw [Category.assoc,hi]; exact pullback.condition)

@[reassoc] theorem change_first :
    change i hi n ≫ first p n = first q n ≫ i := pullback.lift_fst ..

@[reassoc] theorem change_second : change i hi n ≫ second p n = second q n :=
  pullback.lift_snd ..

theorem change_square : IsPullback (change i hi n) (first q n) (first p n) i := by
  refine IsPullback.of_right ?_ (change_first i hi n) (overP_square p n).flip
  rw [change_second,hi]
  exact (overP_square q n).flip

end
end ConjectureE.BrauerGeometry.Image
