import ConjectureE.Adelic.ConfigurationOpen
import ConjectureE.Adelic.AdelicPadding

/-! # The finite flat incidence of a model of the symmetric power

Close the marked graph in the product. Its finiteness follows from
the map to the symmetric quotient. We require flatness of this closure
on the chosen model, as for a resolution dominating the Hilbert model.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ConjectureEGeometry.ProjectiveQuotient ConjectureEGeometry.AuxiliaryIncidence
open ConjectureEGeometry.EtaleBrauer
namespace ConjectureE.GeometricModels
open ZeroCycle Adelic
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k σ : Type} [Field k] {X : Scheme.{0}} (p : X ⟶ Spec (.of k)) [IsProper p]
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)) [IsClosedImmersion i]
    {m : ℕ} (j : Fin m)

/-- A projective smooth model agreeing with the quotient on the
configuration open, with flat marked closure. -/
structure MarkedResolution where
  Y : Scheme.{0}
  s : Y ⟶ Spec (.of k)
  variety : Variety s
  o : (globalConfiguration p (i := i) (Fin m)).toScheme ⟶ Y
  [openImmersion : IsOpenImmersion o]
  ho : o ≫ s = configurationStructure p (i := i) (Fin m)
  π : Y ⟶ globalQuotient p (i := i) (Set.univ : Set (Equiv.Perm (Fin m)))
  hπ : π ≫ quotientStructure p (i := i) (Set.univ : Set (Equiv.Perm (Fin m))) = s
  agrees : o ≫ π = (globalConfiguration p (i := i) (Fin m)).ι
  [flat : Flat (closureParameter s p o (graphInChart p j s o ho))]

namespace MarkedResolution
attribute [instance] openImmersion flat
variable {p i j} (M : MarkedResolution p i j)

instance proper : IsProper M.s := M.variety.proper M.s
instance integral : GeometricallyIntegral M.s := M.variety.geometricallyIntegral

local notation "G" => graphInChart p j M.s M.o M.ho
local notation "A" => closureParameter M.s p M.o G
local notation "B" => closureEvaluation M.s p M.o G

instance finite : IsFinite A :=
  markedClosure_finite p j M.s M.o M.ho M.π M.hπ M.agrees

instance lfp : LocallyOfFinitePresentation A := by
  letI : IsLocallyNoetherian M.Y := LocallyOfFiniteType.isLocallyNoetherian M.s
  infer_instance

/-- The diagram cut out by the scheme-theoretic image of the marked graph. -/
def diagram : FlatDiagram M.s p where
  source := (G ≫ productMap M.s p M.o).image
  left := A
  right := B
  «over» := by simp only [closureEvaluation,closureParameter,Category.assoc,pullback.condition]

theorem square :
    IsPullback (G ≫ productMap M.s p M.o).toImage (markedConfigurationMap p (i := i) j)
      M.diagram.left M.o := by
  simpa only [graphInChart_parameter] using closure_over_configuration M.s p M.o G

theorem chart : M.diagram.ConfigurationOpen i j := by
  refine ⟨M.o,_,M.openImmersion,M.ho,M.square,?_⟩
  change _ ≫ (G ≫ productMap M.s p M.o).imageι ≫ pullback.snd M.s p = _
  rw [← Category.assoc, Scheme.Hom.toImage_imageι, Category.assoc, productMap_snd,
    graphInChart_evaluation]

theorem rank (z : (globalConfiguration p (i := i) (Fin m)).toScheme) (y : M.Y) :
    M.diagram.left.finrank y = m := by
  haveI := M.variety.integral M.s
  refine (M.diagram.left.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace y (M.o z)).trans ?_
  rw [← Scheme.Hom.finrank_of_isPullback _ _ _ _ M.square z]
  exact (globalConfiguration_finrank p (i := i) j z).trans (Fintype.card_fin m)

end MarkedResolution
end
end ConjectureE.GeometricModels
