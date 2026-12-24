import Transfer.PushdownTheorems
import Transfer.BirationalTransfer

/-! # The uniform criterion for successive extensions of number fields

A single choice of prime sets over the ground field works over every
intermediate field. Applying Propositions 4.3 and 4.4 after each finite
extension then yields exactness over every finite extension.
-/

open AlgebraicGeometry CategoryTheory NumberField
open ConjectureEGeometry.EtaleBrauer ConjectureEGeometry.WeilEvaluation
namespace ConjectureE.Transfer
open ZeroCycle Adelic Brauer Lifting Adelic.Arithmetic GeometricModels
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1050000

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of k)) [IsProper p]

theorem primary_approximation_after (hp : Variety p) (fin : FiniteOverExtensions p)
    (app : PrimaryPointApproximation p) (F : Type) [Field F] [NumberField F] [Algebra k F] :
    PrimaryPointApproximation (structureMap F p) := by
  intro n
  obtain ⟨P,hP,hdiv,happ⟩ := app n
  refine ⟨P,hP,hdiv,?_⟩
  intro L _ _ _
  letI : Algebra k L := (algebraMap F L).comp (algebraMap k F) |>.toAlgebra
  haveI : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq' rfl
  have hf : Variety (structureMap F p) := ProjectiveSpace.variety_extension p hp (toBase k F)
  have hl : Variety (structureMap L p) := ProjectiveSpace.variety_extension p hp (toBase k L)
  have hfl : Variety (structureMap L (structureMap F p)) :=
    ProjectiveSpace.variety_extension _ hf (toBase F L)
  have fin' : FiniteOverExtensions (structureMap L (structureMap F p)) :=
    SheafLift.Cyclic.finite_after _ (SheafLift.Cyclic.finite_after p fin F) L
  haveI := finite_modulo_self _ fin'
  have iso : CommonOpen (structureMap L p) (structureMap L (structureMap F p)) :=
    ⟨_,hfl.nonempty _,(iteratedExtensionIso F L p).hom,𝟙 _,inferInstance,inferInstance,
      (iteratedExtensionIso_structure F L p).trans (Category.id_comp _).symm⟩
  exact Birational.point_approximation hl hfl fin' iso (happ L)

/-- The common conclusion of Sections 5 and 6 once the respective
degree-one point approximation arguments have been made. -/
theorem exact_after_of_primary_approximation (hp : Variety p) (fin : FiniteOverExtensions p)
    (app : PrimaryPointApproximation p) : ExactAfter p := by
  intro F _ _ _ _
  haveI : Finite (ModuloConstants (structureMap F p)) := fin F
  exact exact_of_primary_approximation_of_finite _
    (ProjectiveSpace.variety_extension p hp (toBase k F)) (primary_approximation_after p hp fin app F)

end
end ConjectureE.Transfer
