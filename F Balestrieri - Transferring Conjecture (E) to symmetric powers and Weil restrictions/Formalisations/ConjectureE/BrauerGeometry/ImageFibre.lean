import ConjectureE.BrauerGeometry.ImageReduced

/-! # Projective space over the fibre of a point with a chart lift -/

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

/-- The projective point over a fixed base point, retaining homogeneous
coordinates under extension to its field. -/
def fibreP (p : Y ⟶ Spec (.of k)) (y : Spec (.of K) ⟶ Y) (n : ℕ) :
    Proj (projGrading K n) ⟶ overP p n :=
  (overP_square p n).lift (projectiveStructure K n ≫ y) (reduceScalars (y ≫ p) n)
    (by rw [Category.assoc,reduceScalars_over])

@[reassoc] theorem fibreP_first (p : Y ⟶ Spec (.of k)) (y : Spec (.of K) ⟶ Y) (n : ℕ) :
    fibreP p y n ≫ first p n = projectiveStructure K n ≫ y :=
  (overP_square p n).lift_fst ..

@[reassoc] theorem fibreP_second (p : Y ⟶ Spec (.of k)) (y : Spec (.of K) ⟶ Y) (n : ℕ) :
    fibreP p y n ≫ second p n = reduceScalars (y ≫ p) n :=
  (overP_square p n).lift_snd ..

theorem fibreP_square (p : Y ⟶ Spec (.of k)) (y : Spec (.of K) ⟶ Y) (n : ℕ) :
    IsPullback (projectiveStructure K n) (fibreP p y n) y (first p n) := by
  refine IsPullback.of_bot ?_ (fibreP_first p y n).symm (overP_square p n)
  rw [fibreP_second]
  exact (projective_square (y ≫ p) n).flip

section
variable (j : X ⟶ overP p d) (y : Spec (.of K) ⟶ Y)
local notation "𝓧" => pullback y (j ≫ first p d)
local notation "𝒇" => pullback.fst y (j ≫ first p d)
local notation "𝒈" => pullback.snd y (j ≫ first p d)

/-- Embedding of the fibre in the projective space over the point's field. -/
def fibreEmbedding : 𝓧 ⟶ Proj (projGrading K d) :=
  (fibreP_square p y d).lift 𝒇 (𝒈 ≫ j) (by rw [Category.assoc]; exact pullback.condition)

@[reassoc] theorem fibreEmbedding_first :
    fibreEmbedding j y ≫ projectiveStructure K d = 𝒇 :=
  (fibreP_square p y d).lift_fst ..

@[reassoc] theorem fibreEmbedding_second :
    fibreEmbedding j y ≫ fibreP p y d = 𝒈 ≫ j :=
  (fibreP_square p y d).lift_snd ..

theorem fibreEmbedding_square : IsPullback (fibreEmbedding j y) 𝒈 (fibreP p y d) j := by
  refine IsPullback.of_right ?_ (fibreEmbedding_second j y) (fibreP_square p y d)
  rw [fibreEmbedding_first]
  exact IsPullback.of_hasPullback ..

instance closed_fibreEmbedding [IsClosedImmersion j] : IsClosedImmersion (fibreEmbedding j y) :=
  MorphismProperty.of_isPullback (fibreEmbedding_square j y).flip inferInstance

end

end
end ConjectureE.BrauerGeometry.Image
