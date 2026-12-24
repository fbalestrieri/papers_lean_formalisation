import ConjectureE.Core.ProductCovers
import ConjectureE.Weil.WeilPoints

/-! # Geometry of a splitting fibration

The single-class construction via Azumaya representability and the
relative Severi–Brauer theorem gives projective fibres over fields
splitting the class. These fibres provide lifts of field-valued points.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.AuxiliaryProduct
namespace ConjectureE
open ZeroCycle Brauer Adelic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {Y : Scheme.{0}} (s : Y ⟶ Spec (.of k))

/-- The properties of one relative Severi–Brauer space used here.
Only field extensions finite over the ground field occur in the
surjectivity condition. -/
structure SplittingModel (c : Br Y) where
  total : Scheme.{0}
  map : total ⟶ Y
  [smooth : Smooth map]
  [proper : IsProper map]
  projective : ProjectiveOver (map ≫ s)
  killed : brauerPullback map c = 0
  onto : BrauerSurjectiveOver s map
  split : ∀ (F : Type) [Field F] (y : Spec (.of F) ⟶ Y), brauerPullback y c = 0 →
    ∃ n : ℕ, Nonempty (Over.mk (projectiveStructure F n) ≅ Over.mk (pullback.fst y map))

def SplittingModels (k : Type) [Field k] : Prop :=
  ∀ (T : Scheme.{0}) (r : T ⟶ Spec (.of k)), Variety r →
    ∀ c : Br T, Nonempty (SplittingModel r c)

def ProjectiveCovers : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] [CharZero L] (n : ℕ),
    TrivialCovers (Proj (projGrading L n))

theorem projective_covers : ProjectiveCovers := ProjectiveSpace.projective_covers

namespace SplittingModel
attribute [instance] smooth proper
variable {s} {c : Br Y} (M : SplittingModel s c)

theorem lift {F : Type} [Field F] (y : Spec (.of F) ⟶ Y) (hy : brauerPullback y c = 0) :
    ∃ z, z ≫ M.map = y := by
  obtain ⟨n,⟨e⟩⟩ := M.split F y hy
  exact lift_of_projective_fibre _ y n e

end SplittingModel

end
end ConjectureE
