import ConjectureE.SheafLift.BoundedPrimitive

/-! # Units on a finite geometric test -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Third
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

attribute [local instance] inverse_additive inverse_left

attribute [local instance] field_etale
variable {k : Type} [Field k] {X : Scheme.{0}} (p : X ⟶ space k) {E F : Level k}

theorem field_square (E : Level k) :
    extensionStructure E p ≫ (test k E).hom = (baseTest p E).hom ≫ p :=
  (pullback.condition (f := p) (g := fieldExtensionMap E)).symm

abbrev scalarUnits (E : Level k) :
    atField (gm k) E →+ atLevel p (multiplicativeGroup X) E :=
  pull p (inverseImageUnits p) (extensionStructure E p) (field_square p E)

theorem scalar_action (g : Gal(E/k)) (x : atField (gm k) E) :
    scalarUnits p E (res _ (onField k E g) x) =
      res _ (conjugate p g) (scalarUnits p E x) :=
  pull_nat p _ _ (field_square p E) _ (field_square p E)
    _ _ (conjugate_snd p g).symm x

theorem scalar_higher (h : E ≤ F) (x : atField (gm k) E) :
    scalarUnits p F (res _ (higher h) x) = res _ (down p h) (scalarUnits p E x) :=
  pull_nat p _ _ (field_square p F) _ (field_square p E)
    _ _ (scalarMap_snd p (embedding h)).symm x

theorem scalar_units_bijective [CharZero k] [IsProper p] [GeometricallyIntegral p]
    (E : Level k) : Function.Bijective (scalarUnits p E) := by
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : IsProper (extensionStructure E p) :=
    inferInstanceAs (IsProper (pullback.snd p (fieldExtensionMap E)))
  haveI : GeometricallyIntegral (extensionStructure E p) :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd p (fieldExtensionMap E)))
  haveI : GeometricallyIntegral (𝟙 (space E)) := geometric_integral_id _
  have h := global_bijective (𝟙 (space E)) (extensionStructure E p)
    (extensionStructure E p) (Category.comp_id _)
  have he := Units.map_bijective (f := (extensionStructure E p).appTop.hom.toMonoidHom) h
  constructor
  · intro x y e
    obtain ⟨u,rfl⟩ := unit_image _ x
    obtain ⟨v,rfl⟩ := unit_image _ y
    rw [scalarUnits,pull_units,pull_units] at e
    have hu := (show Function.Injective (unitSection X (baseTest p E)) from
      (sectionsUnits _).injective) e
    rw [he.1 hu]
  intro y
  obtain ⟨v,rfl⟩ := unit_image _ y
  obtain ⟨u,rfl⟩ := he.2 v
  exact ⟨unitSection _ _ u,pull_units _ _ _ _⟩

end
end ConjectureE.SheafLift.Third
