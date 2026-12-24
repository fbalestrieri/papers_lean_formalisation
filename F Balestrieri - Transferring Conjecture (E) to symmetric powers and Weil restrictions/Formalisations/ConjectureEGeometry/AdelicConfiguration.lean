import ConjectureEGeometry.ProjectiveCycleRecovery
import ConjectureEGeometry.GlobalTransfer

/-! # Realizing a reduced cycle on a fixed configuration space

The labels and the marked coordinate can be fixed before choosing an affine
chart. Evaluation on the marked fibre recovers the given reduced effective
cycle over the extension field, including its nonsplit closed points.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace ConjectureEGeometry.ProjectiveQuotient
open AffineSymmetricPower SymmetricPowerCharts ZeroCycles
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k σ : Type} [Field k] {X : Scheme} (p : X ⟶ Spec (.of k))
    {i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ k)} [IsClosedImmersion i]
    (K : Type) [Field K] [Algebra k K] (m : ℕ) (j : Fin m)
local notation "W" => globalConfiguration p (i := i) (Fin m)
local notation "s" => configurationStructure p (i := i) (Fin m)

/-- A presentation of the actual marked fibre at a field-valued point, equipped
with its evaluation as a finite closed subscheme of the original variety over K. -/
structure MarkedCycleFibre (y : Spec (.of K) ⟶ (W).toScheme)
    (Z : Finset (ClosedPoint (scalarExtension K p))) where
  ring : CommRingCat
  [algebra : Algebra K ring]
  [finite : Module.Finite K ring]
  immersion : Spec ring ⟶ scalarExtension K p
  [closed : IsClosedImmersion immersion]
  fibreIso : pullback (y ≫ (W).ι) (projection p (i := i) j) ≅ Spec ring
  field_projection : fibreIso.inv ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom (algebraMap K ring))
  immersion_over : immersion ≫ extensionStructure K p = Spec.map (CommRingCat.ofHom (algebraMap K ring))
  evaluation : immersion ≫ extensionProjection K p = fibreIso.inv ≫ pullback.snd _ _ ≫ ProjectiveQuotient.evaluation p j
  cycle_eq : PrincipalDegree.fibreCycle K ring immersion = ∑ x ∈ Z, point x

variable [LocallyOfFiniteType p] [IsSeparated p]
attribute [local instance] pointScalars markedAlgebra finiteCycleFibre cycleFibreClosed

/-- The labels and the marked coordinate can be fixed in advance of the choice
of a chart or a numbering of the geometric support of the given cycle. -/
theorem exists_fixedConfiguration [CharZero k] [CharZero K]
    (hm : 0 < m) (Z : Finset (ClosedPoint (scalarExtension K p)))
    (hdeg : degree (extensionStructure K p) (∑ x ∈ Z, point x) = (m : ℤ)) :
    ∃ y : Spec (.of K) ⟶ (W).toScheme, y ≫ s = fieldExtensionMap K ∧
      Nonempty (MarkedCycleFibre p (i := i) K m j y Z) := by
  classical
  have hZ : Z.Nonempty := by
    by_contra! h
    rw [h, Finset.sum_empty, map_zero] at hdeg
    omega
  obtain ⟨U,a,hd,j₀,h₀⟩ := realizes_nonempty_projectiveCycle p K (i := i) Z hZ
  have same : m = cycleDegree (C := BaseChange k K (sections p U)) K a := by
    exact_mod_cast (hd.trans hdeg).symm
  subst m
  let y := IsOpenImmersion.lift (globalConfiguration p (i := i) _).ι
    (globalPointOfCycle p K U a) (by
      rw [Scheme.Opens.range_ι]
      exact globalPointOfCycle_range_configuration p K U a)
  have hy : y ≫ (globalConfiguration p (i := i) _).ι = globalPointOfCycle p K U a :=
    IsOpenImmersion.lift_fac _ _ _
  refine ⟨y, ?_, ⟨{ ring := .of (geometricFibre (k := k) (A := sections p U) (L := K) j)
                    immersion := projectiveFibreImmersion p K U a j
                    fibreIso := pullback.congrHom hy rfl ≪≫ globalFibreIso p K U a j
                    field_projection := ?_
                    immersion_over := projectiveFibre_over p K U a j
                    evaluation := ?_
                    cycle_eq := ?_ }⟩⟩
  · rw [configurationStructure, ← Category.assoc, hy]
    exact globalPointOfCycle_over p K U a
  · simpa only [Iso.trans_inv, Category.assoc, pullback.congrHom_inv, pullback.map, pullback.lift_fst, Category.comp_id] using
      globalFibreIso_scalar p K U a j
  · simpa only [Iso.trans_inv, Category.assoc, pullback.congrHom_inv, pullback.map, pullback.lift_snd_assoc,
      Category.id_comp] using
      globalFibreIso_projective_evaluation p K U a j
  · exact (projectiveFibreCycle_eq p K U a j).trans ((projectiveFibreCycle_eq p K U a j₀).symm.trans h₀)

end
end ConjectureEGeometry.ProjectiveQuotient
