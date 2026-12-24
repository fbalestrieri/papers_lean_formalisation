import ConjectureEGeometry.IncidenceImmersion

/-! # Scheme-theoretic closure of an incidence in a compactification

Suppose that an incidence scheme is closed in an open of an ambient scheme
and that the composite is quasi-compact. Its scheme-theoretic closure in
the ambient scheme restricts to the given incidence with its scheme structure.
Consequently their fibres at points of the open agree after arbitrary base change.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ConjectureEGeometry.Incidence
noncomputable section
universe u
variable {I U P : Scheme.{u}} (i : I ⟶ U) (j : U ⟶ P)
variable [IsOpenImmersion j] [QuasiCompact (i ≫ j)]

/-- The ideal of the closure restricts to the ideal of the original incidence. -/
theorem closure_ideal_on_open : (i ≫ j).ker.comap j = i.ker := by
  have cart : IsPullback i (𝟙 I) j (i ≫ j) :=
    IsPullback.of_vert_isIso_mono ⟨by simp⟩
  ext W : 2
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  exact (Scheme.ker_ideal_of_isPullback_of_isOpenImmersion _ _ _ _ cart W).symm

variable [IsClosedImmersion i]

/-- Restriction to the specified open recovers the incidence as a closed subscheme. -/
theorem closure_square : IsPullback i (i ≫ j).toImage j (i ≫ j).imageι := by
  apply isPullback_of_isClosedImmersion
  · simp
  · rw [Scheme.Hom.imageι, Scheme.IdealSheafData.ker_subschemeι]
    exact closure_ideal_on_open i j

end
end ConjectureEGeometry.Incidence
