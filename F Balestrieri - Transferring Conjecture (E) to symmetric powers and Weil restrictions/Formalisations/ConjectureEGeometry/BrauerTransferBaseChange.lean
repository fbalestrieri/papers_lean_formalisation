import ConjectureEGeometry.BrauerAdjunctionSquare
import ConjectureEGeometry.BrauerBaseChangeCoefficients
import ConjectureEGeometry.BrauerExtSquare
import ConjectureEGeometry.BrauerFiniteEtaleExact

/-! # Cartesian base change of finite étale transfer

For a cartesian square of schemes, inverse image along the horizontal maps
commutes with finite étale transfer along the vertical maps. The comparison
is obtained on Ext from the mate between the small étale sheaf functors,
with the constant and unit sheaves supplying its endpoint squares.
-/
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
namespace ConjectureEGeometry.EtaleBrauer
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {h : X' ⟶ X} {g : Y' ⟶ Y}

local instance (p : X ⟶ Y) : (etaleDirectImage p).IsRightAdjoint := (etaleAdj p).isRightAdjoint
local instance (p : X ⟶ Y) : (etaleDirectImage p).Additive := Functor.additive_of_preserves_binary_products _
local instance (p : X ⟶ Y) : (etaleInverseImage p).Additive := Functor.additive_of_preserves_binary_products _
local instance (p : X ⟶ Y) [IsFinite p] [Etale p] : PreservesFiniteColimits (etaleDirectImage p) :=
  finiteEtaleDirectImage_exact p

/-- The transfer on the actual cohomological Brauer group of a scheme. -/
abbrev finiteEtaleBrauerTransfer (p : X ⟶ Y) [IsFinite p] [Etale p] :=
  finiteFlatTransfer p

private theorem transposeUnits (p : X ⟶ Y) :
    (etaleAdj p).homEquiv _ _ (inverseImageUnits p) = unitsToDirectImage p := Equiv.apply_symm_apply _ _

/-- Cartesian base change for the finite flat norm on cohomology whenever
the two direct images preserve finite colimits. -/
theorem finiteFlatCohomologicalTransfer_baseChange (cart : IsPullback h f' f g)
    [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] [PreservesFiniteColimits (etaleDirectImage f)]
    [IsFinite f'] [Flat f'] [LocallyOfFinitePresentation f'] [PreservesFiniteColimits (etaleDirectImage f')]
    (n : ℕ) (b : Sheaf.H.{u} (multiplicativeGroup X) n) :
    cohomologicalPullback g n (cohomologicalTransfer f (finiteFlatNorm f) n b) =
      cohomologicalTransfer f' (finiteFlatNorm f') n (cohomologicalPullback h n b) := by
  let A := AddCommGrpCat.of (ULift.{u} ℤ)
  let α := directImageSquare cart
  let τ := pullPushMate (etaleAdj h) (etaleAdj g) α
  apply transport_ext_square (etaleDirectImage f) (etaleInverseImage g) (etaleInverseImage h) (etaleDirectImage f') τ b
    (constantDiagonal f A) (finiteFlatNorm f) ((inverseImageConstant g).inv.app A) (inverseImageUnits g)
    ((inverseImageConstant h).inv.app A) (inverseImageUnits h) (constantDiagonal f' A) (finiteFlatNorm f')
  · exact mate_constant_square (etaleAdj h) (etaleAdj g) α ((inverseImageConstant h).app A)
      ((inverseImageConstant g).app A) (constantDiagonal f A) (constantDiagonal f' A) (constantDiagonal_square cart A)
  · apply mate_norm_square (etaleAdj h) (etaleAdj g) α (inverseImageUnits h) (inverseImageUnits g)
    rw [transposeUnits, transposeUnits]
    exact finiteFlatNorm_square cart

/-- The same base change on torsion classes in degree two. -/
theorem finiteFlatBrauerTransfer_baseChange (cart : IsPullback h f' f g)
    [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] [PreservesFiniteColimits (etaleDirectImage f)]
    [IsFinite f'] [Flat f'] [LocallyOfFinitePresentation f'] [PreservesFiniteColimits (etaleDirectImage f')]
    (b : Brauer X) : brauerPullback g (finiteFlatTransfer f b) = finiteFlatTransfer f' (brauerPullback h b) :=
  Subtype.ext (finiteFlatCohomologicalTransfer_baseChange cart 2 b.val)

end
end ConjectureEGeometry.EtaleBrauer
