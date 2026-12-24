import ConjectureEGeometry.ConfigurationOpen
import ConjectureEGeometry.IncidenceRealization

/-! # Reduced cycles land in the finite étale configuration open

A single ground-field function separates the distinct geometric points of a
reduced effective cycle. Its discriminant is nonzero at the descended K-point.
The point therefore factors through the union of principal discriminant opens.
-/
open AlgebraicGeometry CategoryTheory
namespace ConjectureEGeometry.AffineSymmetricPower
noncomputable section
universe u

variable {k K A : Type u} [Field k] [Field K] [CharZero k] [CharZero K] [Algebra k K]
  [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
variable (K) (z : Finset (MaximalSpectrum (BaseChange k K A)))
local notation "I" => Fin (cycleDegree (C := BaseChange k K A) K z)
attribute [local instance] pointScalars

theorem exists_nonvanishing_discriminant :
    ∃ a : A, pointOfCycle K z (discriminant (k := k) (ι := I) a) ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_separating_element (tupleOfCycle K z) (tupleOfCycle_injective K z)
  refine ⟨a, fun hz => ?_⟩
  apply nonzero_discriminant (tupleOfCycle K z) (pointOfCycle_overClosure K z) a ha
  change algebraMap K (AlgebraicClosure K) (pointOfCycle K z (discriminant (k := k) a)) = 0
  rw [hz, map_zero]

theorem schemePointOfCycle_range_configuration :
    Set.range (schemePointOfCycle K z) ⊆ Set.range (configurationOpen k A I).ι := by
  obtain ⟨a, ha⟩ := exists_nonvanishing_discriminant K z
  rintro y ⟨x, rfl⟩
  rw [Scheme.Opens.range_ι]
  apply TopologicalSpace.Opens.mem_iSup.mpr
  refine ⟨a, ?_⟩
  change pointOfCycle K z (discriminant (k := k) (ι := I) a) ∉ x.asIdeal
  rw [show (x : PrimeSpectrum K) = (⊥ : PrimeSpectrum K) from Subsingleton.elim _ _]
  exact fun h => ha ((Ideal.mem_bot.mp h))

/-- The descended field-valued point in the configuration open of the fixed affine symmetric power. -/
def configurationPointOfCycle : Spec (.of K) ⟶ (configurationOpen k A I).toScheme :=
  IsOpenImmersion.lift (configurationOpen k A I).ι (schemePointOfCycle K z)
    (schemePointOfCycle_range_configuration K z)

@[reassoc] theorem configurationPointOfCycle_over :
    configurationPointOfCycle K z ≫ (configurationOpen k A I).ι = schemePointOfCycle K z :=
  IsOpenImmersion.lift_fac _ _ _

end
end ConjectureEGeometry.AffineSymmetricPower
