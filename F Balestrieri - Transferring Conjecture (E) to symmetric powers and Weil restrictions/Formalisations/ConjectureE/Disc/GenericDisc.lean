import ConjectureE.Disc.FormalDisc

/-! # The finite extension on the punctured formal disc -/

open scoped PowerSeries nonZeroDivisors
open Module
namespace ConjectureE.Disc
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable (F L : Type) [Field F] [Field L] [Algebra F L] [Module.Finite F L]

abbrev Generic (F : Type) [Field F] := FractionRing F⟦X⟧

attribute [local instance] seriesScalars finite free

theorem generic_inj : Function.Injective (algebraMap F⟦X⟧ (Generic L)) := by
  rw [IsScalarTower.algebraMap_eq F⟦X⟧ L⟦X⟧ (Generic L)]
  exact (IsFractionRing.injective L⟦X⟧ (Generic L)).comp
    (FaithfulSMul.algebraMap_injective F⟦X⟧ L⟦X⟧)

/-- The map of fraction fields obtained by extending the coefficients. -/
abbrev genericAlgebra : Algebra (Generic F) (Generic L) :=
  (IsFractionRing.lift (K := Generic F) (generic_inj F L)).toAlgebra

attribute [local instance] genericAlgebra

theorem genericSeriesScalars : IsScalarTower F⟦X⟧ (Generic F) (Generic L) :=
  IsScalarTower.of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap (K := Generic F)
    (generic_inj F L) x).symm

attribute [local instance] genericSeriesScalars

theorem genericFieldScalars : IsScalarTower F (Generic F) (Generic L) := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  rw [IsScalarTower.algebraMap_apply F F⟦X⟧ (Generic L),
    IsScalarTower.algebraMap_apply F F⟦X⟧ (Generic F),
    IsScalarTower.algebraMap_apply F⟦X⟧ (Generic F) (Generic L)]

theorem genericPushout : Algebra.IsPushout F⟦X⟧ L⟦X⟧ (Generic F) (Generic L) :=
  Algebra.isPushout_of_isLocalization F⟦X⟧⁰ _ _ _

def genericBasis : Basis (Fin (finrank F L)) (Generic F) (Generic L) :=
  (basis F L (Module.finBasis F L)).localizationLocalization (Generic F) F⟦X⟧⁰ (Generic L)

theorem genericFinite : Module.Finite (Generic F) (Generic L) :=
  Module.Finite.of_basis (genericBasis F L)

theorem generic_rank : finrank (Generic F) (Generic L) = finrank F L :=
  (finrank_eq_card_basis (genericBasis F L)).trans (Fintype.card_fin _)

end
end ConjectureE.Disc
