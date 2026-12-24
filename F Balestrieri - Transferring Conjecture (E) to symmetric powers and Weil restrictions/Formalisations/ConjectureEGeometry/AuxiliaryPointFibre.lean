import ConjectureEGeometry.ChowFiniteFlatRealNorm
import ConjectureEGeometry.WeilChow

/-! # The fundamental cycle of an embedded finite fibre

Pullback of the field point gives the local lengths of the finite algebra.
Pushing this cycle along a closed immersion preserves all the coefficients
because the residue field degrees are one.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureEGeometry.Incidence
open ZeroCycles FlatCurvePullback
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false

section FieldFibre
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] [Module.Finite k A]
local notation "a" => Spec.map (CommRingCat.ofHom (algebraMap k A))
local instance specFinite : IsFinite a := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
attribute [local instance] Ideal.Quotient.field

/-- On a finite algebra over a field the finite pullback of its unique point
has the intrinsic local lengths of the algebra. -/
theorem pull_field_algebra : pullCycles a (point (Localization.fieldPoint k)) =
    PrincipalDegree.fibreCycle k A (𝟙 _) := by
  classical
  letI : IsArtinianRing A := isArtinian_of_tower k inferInstance
  letI := Fintype.ofFinite (MaximalSpectrum A)
  let x := Localization.fieldPoint k
  letI := Fintype.ofFinite (closedAbove a x)
  let c (m : MaximalSpectrum A) : ClosedPoint (Spec (.of A)) :=
    imagePoint (PrincipalDegree.residueImmersion A (𝟙 _) m) (Localization.fieldPoint (PrincipalDegree.Residue A m))
  have cm (m : MaximalSpectrum A) : (c m).val = m.toPrimeSpectrum := by
    change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m.asIdeal)) ≫ 𝟙 _) _ = _
    rw [Category.comp_id]
    exact AffineSymmetricPower.residuePoint_on_chart m
  let lift (m : MaximalSpectrum A) : closedAbove a x :=
    ⟨c m, Subtype.ext (Subsingleton.elim _ _)⟩
  let bij : MaximalSpectrum A ≃ closedAbove a x := Equiv.ofBijective lift (by
    constructor
    · intro m n e
      exact MaximalSpectrum.toPrimeSpectrum_injective
        (((cm m).symm.trans (congrArg (fun z : closedAbove a x => z.val.val) e)).trans (cm n))
    · intro z
      let m := IsArtinianRing.primeSpectrumEquivMaximalSpectrum z.val.val
      exact ⟨m,Subtype.ext (Subtype.ext (cm m))⟩)
  have length (m : MaximalSpectrum A) : fibreLength a (c m).val = PrincipalDegree.multiplicity m := by
    rw [cm]
    let y := m.toPrimeSpectrum
    have sc (v : Spec (.of k)) : IsField ((Spec (.of k)).presheaf.stalk v) := by
      rw [Subsingleton.elim v (IsLocalRing.closedPoint k)]
      exact (stalkClosedPointIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv.isField (Field.toIsField k)
    have hJ : localFibreIdeal a y = ⊥ := by
      simp only [localFibreIdeal, IsLocalRing.isField_iff_maximalIdeal_eq.mp (sc (a y)), Ideal.map_bot]
    let e := (localFibreIdeal a y).quotEquivOfEqBot hJ
    exact congrArg ENat.toNat (e.length_eq.trans
      (ringLength_congr ((StructureSheaf.stalkIso A y).symm.toRingEquiv.toCommRingCatIso)))
  change FreeAbelianGroup.lift _ (FreeAbelianGroup.of x) = ∑ m : MaximalSpectrum A, PrincipalDegree.multiplicity m • point (c m)
  rw [FreeAbelianGroup.lift_apply_of, ← bij.sum_comp (fun w : closedAbove a x => fibreLength a w.val.val • point w.val)]
  exact Finset.sum_congr rfl fun m _ => congrArg (· • point (c m)) (length m)

/-- Pushing the intrinsic fundamental cycle along an embedding of the finite
fibre gives its embedded cycle, with all residue field degrees equal to one. -/
theorem push_fibreCycle_embedded {X : Scheme.{u}} (b : Spec (.of A) ⟶ X) [IsClosedImmersion b] :
    pushforward b (PrincipalDegree.fibreCycle k A (𝟙 _)) = PrincipalDegree.fibreCycle k A b := by
  classical
  simp only [PrincipalDegree.fibreCycle, map_sum, map_nsmul, pushforward_point,
    Localization.multiplicity_closedImmersion, one_smul]
  rfl

end FieldFibre

end
end ConjectureEGeometry.Incidence
