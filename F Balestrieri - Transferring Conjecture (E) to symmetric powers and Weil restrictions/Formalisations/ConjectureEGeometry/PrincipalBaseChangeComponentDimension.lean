import ConjectureEGeometry.PrincipalBaseChangeCycles

/-! # Reduced subschemes of irreducible components

The vanishing ideal of a component defines an integral closed subscheme. It is
Noetherian if the ambient scheme is Noetherian.
-/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ConjectureEGeometry.ZeroCycles ConjectureEGeometry.PrincipalOrders
namespace ConjectureEGeometry.PrincipalBaseChange
universe u
noncomputable section

variable {Z : Scheme.{u}} (j : irreducibleComponents Z)

/-- The vanishing ideal of a maximal irreducible closed subset. -/
abbrev componentIdeal : Z.IdealSheafData :=
  .vanishingIdeal ⟨j.val, isClosed_of_mem_irreducibleComponents _ j.property⟩

abbrev componentScheme : Scheme.{u} := (componentIdeal j).subscheme

abbrev componentι : componentScheme j ⟶ Z := (componentIdeal j).subschemeι

instance component_integral : IsIntegral (componentScheme j) := by
  apply (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
  refine ⟨Subtype.irreducibleSpace j.property.1, ?_⟩
  apply +allowSynthFailures @IsReduced.of_openCover (𝒰 := (componentIdeal j).subschemeCover.openCover)
  intro U
  change Z.affineOpens at U
  haveI : _root_.IsReduced (Γ(Z, U) ⧸ (componentIdeal j).ideal U) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (PrimeSpectrum.isRadical_vanishingIdeal _)
  exact inferInstanceAs (IsReduced (Spec (.of (Γ(Z, U) ⧸ (componentIdeal j).ideal U))))

instance component_noetherian [IsNoetherian Z] : IsNoetherian (componentScheme j) where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (componentι j)
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (componentι j)

end
end ConjectureEGeometry.PrincipalBaseChange
