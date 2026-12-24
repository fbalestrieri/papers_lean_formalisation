import Transfer.PushdownComponents

/-! # Proper pushforward and arbitrary field extension in Proposition 4.3

The formula is proved in the free group of zero-cycles and then descended
to the ordinary Chow groups. The fields indexing the sum are the maximal
quotients of the tensor product.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.ZeroCycles.Localization
open ConjectureEGeometry.WeilEvaluation
namespace ConjectureE.Transfer.Pushdown
open ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {F : Type} [Field F] {X : Scheme.{0}} (p : X ⟶ Spec (.of F))
    (L K : Type) [Field L] [Field K] [Algebra F L] [Algebra F K]

section IteratedBaseChange

variable (E : Type) [Field E] [Algebra F E] [Algebra L E] [Algebra K E]
    [IsScalarTower F L E] [IsScalarTower F K E]

/-- Comparison of the two presentations of the base change to E. -/
def transpose : extended E (structureMap L p) ≅ extended E (structureMap K p) :=
  iteratedExtensionIso L E p ≪≫ (iteratedExtensionIso K E p).symm

theorem transpose_structure :
    (transpose p L K E).hom ≫ structureMap E (structureMap K p) =
      structureMap E (structureMap L p) := by
  have eq : (iteratedExtensionIso K E p).hom ≫ structureMap E p = structureMap E (structureMap K p) :=
    iteratedExtensionIso_structure K E p
  rw [← eq,transpose,Iso.trans_hom,Iso.symm_hom,Category.assoc,
    Iso.inv_hom_id_assoc]
  exact iteratedExtensionIso_structure L E p

theorem transpose_projection :
    (transpose p L K E).hom ≫ projection E (structureMap K p) ≫ projection K p =
      projection E (structureMap L p) ≫ projection L p := by
  have eq : (iteratedExtensionIso K E p).hom ≫ projection E p =
      projection E (structureMap K p) ≫ projection K p := iteratedExtensionIso_projection K E p
  rw [← eq,transpose,Iso.trans_hom,Iso.symm_hom,Category.assoc,
    Iso.inv_hom_id_assoc]
  exact iteratedExtensionIso_projection L E p

variable [IsProper p]

def transposeChow : CH0 (structureMap E (structureMap L p)) →+
    CH0 (structureMap E (structureMap K p)) :=
  CH0.push _ _ (transpose p L K E).hom (transpose_structure p L K E)

end IteratedBaseChange

attribute [local instance] Weil.rightFactor rightScalars

local notation "J" => Factor F K L
local notation "A" => FactorField F K L
local notation "f" => structureMap L p
local notation "g" => structureMap L p ≫ toBase F L

theorem factor_projection (j : J) :
    component K (f) j ≫ extendMap K (g) p (projection L p) pullback.condition =
    (transpose p L K (A j)).hom ≫ projection (A j) (structureMap K p) := by
  apply pullback.hom_ext
  · change _ ≫ projection K p = _ ≫ projection K p
    rw [Category.assoc,extendMap_fst,component_source_assoc,Category.assoc,transpose_projection]
  · change _ ≫ structureMap K p = _ ≫ structureMap K p
    rw [Category.assoc,extendMap_snd,component_target,Category.assoc,
      show projection (A j) (structureMap K p) ≫ structureMap K p =
        structureMap (A j) (structureMap K p) ≫ toBase K (A j) from pullback.condition,
      ← Category.assoc,transpose_structure]

variable [CharZero F] [CharZero L] [Module.Finite F L] [IsProper p]

theorem baseChange_norm (z : ZeroCycle (extended L p)) :
    baseChange K p (ZeroCycle.norm L p z) = ∑ j : J, ZeroCycle.norm (A j) (structureMap K p)
      (ConjectureEGeometry.ZeroCycles.pushforward (transpose p L K (A j)).hom
        (baseChange (A j) (structureMap L p) z)) := by
  haveI : IsFinite (toBase F L) := finite_over_base
  haveI := projection_finite L p
  haveI := LocallyOfFiniteType.jacobsonSpace p
  haveI := LocallyOfFiniteType.jacobsonSpace (structureMap K p)
  haveI := LocallyOfFiniteType.jacobsonSpace (structureMap K (g))
  haveI := extendMap_ft K (g) p (projection L p) pullback.condition
  change baseChange K p (push (projection L p) z) = _
  rw [baseChange_push K (g) p (projection L p) pullback.condition,baseChange_components,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  haveI := projection_finite (A j) (structureMap K p)
  haveI := LocallyOfFiniteType.jacobsonSpace (structureMap (A j) (structureMap K p))
  change push (extendMap K (g) p (projection L p) pullback.condition)
      (push (component K (f) j) (baseChange (A j) (f) z)) =
    push (projection (A j) (structureMap K p))
      (push (transpose p L K (A j)).hom (baseChange (A j) (f) z))
  rw [← push_comp,← push_comp,push_congr (factor_projection p L K j)]

/-- Scalar extension commutes with the transfer in the form needed by
Proposition 4.3. All summands use ordinary Chow groups. -/
theorem scalarExtension_transfer (a : CH0 (structureMap L p)) :
    CH0.scalarExtension K p (CH0.transfer p L (CH0.normDescends p L) a) =
      ∑ j : J, CH0.transfer (structureMap K p) (A j) (CH0.normDescends _ _)
        (transposeChow p L K (A j) (CH0.scalarExtension (A j) (structureMap L p) a)) := by
  obtain ⟨z,rfl⟩ := CH0.mk_surjective _ a
  change CH0.scalarExtension K p (CH0.mk p (ZeroCycle.norm L p z)) = _
  rw [CH0.scalarExtension_mk,baseChange_norm,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  haveI := LocallyOfFiniteType.jacobsonSpace (structureMap (A j) (structureMap K p))
  rw [CH0.scalarExtension_mk,transposeChow,CH0.push_mk]
  rfl

end
end ConjectureE.Transfer.Pushdown
