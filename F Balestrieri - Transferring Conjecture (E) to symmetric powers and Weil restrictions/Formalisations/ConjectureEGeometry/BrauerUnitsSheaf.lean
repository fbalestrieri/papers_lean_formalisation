import ConjectureEGeometry.BrauerSheafNorm
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.Algebra.Category.Ring.Adjunctions

/-! # Units on the small étale site

Global sections are a sheaf for the big étale topology by the Γ–Spec
adjunction and subcanonicity. Restriction to the small site and preservation
of limits by the units functor identify the presheaf of units with the actual
coefficient sheaf used in the definition of the Brauer group.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
universe u
namespace ConjectureEGeometry.EtaleBrauer
noncomputable section
local instance : Scheme.etaleTopology.Subcanonical := .of_le Scheme.etaleTopology_le_proetaleTopology

private def gammaRepresented (R : CommRingCat.{u}) : (Scheme.Γ ⋙ coyoneda.obj (op R)).RepresentableBy (Spec R) where
  homEquiv {X} := ((ΓSpec.adjunction.homEquiv X (op R)).symm).trans
    { toFun := Quiver.Hom.unop, invFun := Quiver.Hom.op, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  homEquiv_comp {X X'} g h := by
    change ((ΓSpec.adjunction.homEquiv X (op R)).symm (g ≫ h)).unop = _
    rw [ΓSpec.adjunction.homEquiv_naturality_left_symm]
    rfl

theorem gamma_etale : Presheaf.IsSheaf Scheme.etaleTopology Scheme.Γ.{u} := by
  intro R
  letI := (gammaRepresented R).isRepresentable
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

local instance (X : Scheme.{u}) : (Scheme.Etale.forget X).IsContinuous X.smallEtaleTopology (Scheme.etaleTopology.over X) := by
  change (MorphismProperty.Over.forget @Etale ⊤ X).IsContinuous _ _
  letI : Functor.PreservesOneHypercovers.{u+1} (MorphismProperty.Over.forget @Etale ⊤ X) X.smallEtaleTopology (Scheme.etaleTopology.over X) :=
    Functor.PreservesOneHypercovers.of_coverPreserving (Functor.inducedTopology_coverPreserving _ _)
  infer_instance
theorem units_isSheaf (X : Scheme.{u}) : Presheaf.IsSheaf X.smallEtaleTopology (unitsPresheaf X) := by
  let F := Scheme.Etale.forget X ⋙ Over.forget X
  haveI : F.IsContinuous X.smallEtaleTopology Scheme.etaleTopology := by exact Functor.isContinuous_comp _ _ X.smallEtaleTopology (Scheme.etaleTopology.over X) Scheme.etaleTopology
  apply F.op_comp_isSheaf_of_isSheaf X.smallEtaleTopology Scheme.etaleTopology
  let G := forget₂ CommRingCat.{u} CommMonCat ⋙ CommMonCat.units ⋙ CommGrpCat.toAddCommGrp
  letI : CommGrpCat.toAddCommGrp.{u}.IsRightAdjoint := commGroupAddCommGroupEquivalence.symm.toAdjunction.isRightAdjoint
  letI : G.IsRightAdjoint := by dsimp [G]; infer_instance
  letI : PreservesLimitsOfSize.{u,u+1} G := (Adjunction.ofIsRightAdjoint G).rightAdjoint_preservesLimits
  exact Presheaf.isSheaf_comp_of_isSheaf _ _ G gamma_etale

/-- The canonical identification from raw units to their sheafification. -/
def unitsSheafIso (X : Scheme.{u}) : unitsPresheaf X ≅ (multiplicativeGroup X).obj := by
  unfold multiplicativeGroup
  exact @asIso _ _ _ _ (toSheafify X.smallEtaleTopology (unitsPresheaf X))
    (CategoryTheory.isIso_toSheafify _ (units_isSheaf X))

end
end ConjectureEGeometry.EtaleBrauer
