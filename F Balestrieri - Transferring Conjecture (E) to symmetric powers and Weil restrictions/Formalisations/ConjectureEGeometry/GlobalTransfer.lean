import ConjectureEGeometry.GlobalConfiguration

/-! # Structure and evaluation on the global configuration open

The quotient is locally of finite type over the ground field. On the marked
configuration open, evaluation and projection to the configuration space
induce the same map to the ground field.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureEGeometry.ProjectiveQuotient
open AffineSymmetricPower SymmetricPowerCharts ZeroCycles
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k σ : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
  {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]
  {ι : Type} [Fintype ι] [DecidableEq ι] [LocallyOfFiniteType p]

instance quotientStructure_finiteType (G : Set (Equiv.Perm ι)) :
    LocallyOfFiniteType (quotientStructure p (i := i) G) := by
  apply IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType) (chartCover p G)
  intro U
  change LocallyOfFiniteType (chartInclusion p G U ≫ quotientStructure p G)
  rw [chart_structure, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

variable (j : ι) [IsSeparated p]
local notation "W" => globalConfiguration p (i := i) ι
local notation "π" => projection p (i := i) j
abbrev configurationStructure (ι : Type) [Fintype ι] [DecidableEq ι] :=
  (globalConfiguration p ι (i := i)).ι ≫ quotientStructure p (i := i) Set.univ

abbrev configurationEvaluation := (π ⁻¹ᵁ W).ι ≫ evaluation p j

local notation "s" => configurationStructure p (i := i) ι
local notation "q" => configurationEvaluation p (i := i) j

omit [LocallyOfFiniteType p] [IsSeparated p] in
theorem configurationEvaluation_over : q ≫ p = (π ∣_ W) ≫ s := by
  unfold configurationEvaluation configurationStructure
  rw [← Category.assoc (π ∣_ W), morphismRestrict_ι, Category.assoc, Category.assoc, evaluation_over,
    forgetGlobal_over]

end
end ConjectureEGeometry.ProjectiveQuotient
