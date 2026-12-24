import ConjectureEGeometry.CorrespondenceCycleClass

/-! # Bounding Krull dimension on open charts

A uniform upper bound for the dimensions of open charts covering the scheme
bounds the coheight of every point.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureEGeometry.CorrespondenceCycles
open ZeroCycles
open scoped TensorProduct
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- An upper bound for dimension can be checked on open charts. -/
theorem dimension_le_of_charts (X : Scheme.{u}) (d : WithBot ℕ∞)
    (charts : ∀ x : X, ∃ (Y : Scheme.{u}) (i : Y ⟶ X), IsOpenImmersion i ∧ x ∈ Set.range i ∧ topologicalKrullDim Y ≤ d) :
    topologicalKrullDim X ≤ d := by
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)), Order.krullDim_eq_iSup_coheight]
  apply iSup_le
  intro x
  obtain ⟨Y,i,hi,⟨y,rfl⟩,hd⟩ := charts x
  rw [coheight_eq_of_isOpenImmersion]
  refine (Order.coheight_le_krullDim y).trans ?_
  simpa only [topologicalKrullDim, Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))] using hd

end
end ConjectureEGeometry.CorrespondenceCycles
