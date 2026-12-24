import ConjectureEGeometry.AuxiliaryIncidenceClosure
import Mathlib.RingTheory.DedekindDomain.Dvr

/-! # The marked graph on a configuration chart

The graph embeds as a closed subscheme of the relative product over the chart.
Its composite with the inclusion into the ambient product is quasi-compact.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureEGeometry.ProjectiveQuotient
open SymmetricPowerCharts ZeroCycles
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k σ : Type} [Field k] {X Y V : Scheme} (p : X ⟶ Spec (.of k))
  {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]
  {m : ℕ} (j : Fin m)
local notation "W" => globalConfiguration p (i := i) (Fin m)
local notation "π" => projection p (i := i) j
variable (s : Y ⟶ Spec (.of k)) (u : (globalConfiguration p (i := i) (Fin m)).toScheme ⟶ Y)
  (hu : u ≫ s = configurationStructure p (i := i) (Fin m))

/-- The marked graph in the product written using the chart of the chosen model. -/
def graphInChart : (π ⁻¹ᵁ W).toScheme ⟶ pullback (u ≫ s) p :=
  configurationGraph p j ≫ (pullback.congrHom hu.symm (rfl : p = p)).hom

@[reassoc (attr := simp)] theorem graphInChart_parameter :
    graphInChart p j s u hu ≫ pullback.fst (u ≫ s) p = (π ∣_ W) := by
  simp [graphInChart, configurationGraph, pullback.congrHom_hom, pullback.map]

@[reassoc (attr := simp)] theorem graphInChart_evaluation :
    graphInChart p j s u hu ≫ pullback.snd (u ≫ s) p = configurationEvaluation p j := by
  simp [graphInChart, configurationGraph, pullback.congrHom_hom, pullback.map]

variable [LocallyOfFiniteType p] [IsSeparated p]
instance graphInChart_closed : IsClosedImmersion (graphInChart p j s u hu) := by
  letI := configurationGraph_closed p (i := i) j
  unfold graphInChart
  infer_instance

variable [IsOpenImmersion u] [LocallyOfFiniteType s]
instance markedGraph_quasiCompact :
    QuasiCompact (graphInChart p j s u hu ≫ AuxiliaryIncidence.productMap s p u) := by
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsLocallyNoetherian (pullback s p) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst s p)
  infer_instance

end
end ConjectureEGeometry.ProjectiveQuotient
