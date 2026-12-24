import ConjectureEGeometry.AdelicConfiguration

/-! # The marked fibre over the configuration open

The finite algebra recovering a local cycle is the cartesian fibre of the
restricted marking map. Its evaluation is the original closed immersion into
the scalar extension followed by projection.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureEGeometry.ProjectiveQuotient
open ZeroCycles
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] MvPolynomial.gradedAlgebra MarkedCycleFibre.algebra
variable {k σ : Type} [Field k] {X : Scheme} {p : X ⟶ Spec (.of k)}
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]
    {K : Type} [Field K] [Algebra k K] {m : ℕ} {j : Fin m}
local notation "W" => globalConfiguration p (i := i) (Fin m)
local notation "π" => projection p (i := i) j
variable {y : Spec (.of K) ⟶ (globalConfiguration p (i := i) (Fin m)).toScheme}
    {Z : Finset (ClosedPoint (scalarExtension K p))}
    (F : MarkedCycleFibre p (i := i) K m j y Z)

/-- The two maps from the marked algebra to the restricted incidence and to the
ground field form a pullback, compatible with the evaluation defining its cycle. -/
theorem MarkedCycleFibre.exists_marked_cartesian :
    ∃ b : Spec F.ring ⟶ (π ⁻¹ᵁ W).toScheme,
      IsPullback b (Spec.map (CommRingCat.ofHom (algebraMap K F.ring))) (π ∣_ W) y ∧
      b ≫ configurationEvaluation p j = F.immersion ≫ extensionProjection K p := by
  let a := F.fibreIso.inv ≫ pullback.snd _ _
  have big : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap K F.ring))) a (y ≫ (W).ι) π := by
    apply IsPullback.of_iso_pullback _ F.fibreIso.symm F.field_projection rfl
    constructor
    rw [← F.field_projection, Category.assoc, pullback.condition]
    exact (Category.assoc _ _ _).symm
  let right := (isPullback_morphismRestrict π W).flip
  refine ⟨_, big.flip.of_right' right, ?_⟩
  exact ((reassoc_of% (right.lift_fst ..)) _).trans F.evaluation.symm

end
end ConjectureEGeometry.ProjectiveQuotient
