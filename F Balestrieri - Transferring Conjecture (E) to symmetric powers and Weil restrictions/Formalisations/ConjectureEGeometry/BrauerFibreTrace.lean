import ConjectureEGeometry.FiniteFibre
import ConjectureEGeometry.BrauerFunctor

/-! # The Brauer pairing and proper pushforward

Suppose restriction multiplies the invariant by the field degree. Evaluating
in the residue field of each closed point then makes proper pushforward of
cycles adjoint to pullback of Brauer classes.
-/

open AlgebraicGeometry CategoryTheory
open ConjectureEGeometry.ZeroCycles ConjectureEGeometry.EtaleBrauer
namespace ConjectureEGeometry.BrauerFibreTrace
noncomputable section
universe u v
variable (k : Type u) [Field k] (D : Type v) [AddCommGroup D]

/-- At each finite extension, the invariant is indexed by the actual ground-field map. -/
structure FieldInvariants where
  value : ∀ {L : Type u} [Field L] (φ : k →+* L), φ.Finite → Brauer (Spec (.of L)) →+ D
  restrict : ∀ {L E : Type u} [Field L] [Field E] (φ : k →+* L) (ψ : L →+* E)
    (hφ : φ.Finite) (hψ : ψ.Finite) (b : Brauer (Spec (.of L))),
    value (ψ.comp φ) (hψ.comp hφ) (brauerPullback (Spec.map (CommRingCat.ofHom ψ)) b) =
      fieldDegree ψ • value φ hφ b

variable {k D} (χ : FieldInvariants k D)
variable {Y X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]

/-- Pull a class to a closed point and evaluate in its residue field. -/
def closedValue (x : ClosedPoint X) : Brauer X →+ D :=
  (χ.value (baseFieldMap p x).hom (baseFieldMap_finite p x)).comp
    (brauerPullback (X.fromSpecResidueField x.val))

def evalCycle : ZeroCycles.Cycle X →+ (Brauer X →+ D) := FreeAbelianGroup.lift (closedValue χ p)

@[simp] theorem evalCycle_point (x : ClosedPoint X) :
    evalCycle χ p (point x) = closedValue χ p x := FreeAbelianGroup.lift_apply_of _ _

/-- Proper pushforward and Brauer pullback are adjoint, including when a closed
point maps with nontrivial residue degree. -/
theorem eval_pushforward (g : Y ⟶ X) [IsProper g] (z : ZeroCycles.Cycle Y) (b : Brauer X) :
    evalCycle χ p (pushforward g z) b = evalCycle χ (g ≫ p) z (brauerPullback g b) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of y =>
    rw [show FreeAbelianGroup.of y = point y from rfl, pushforward_point, map_nsmul,
      evalCycle_point, evalCycle_point, AddMonoidHom.nsmul_apply]
    let x := imagePoint g y
    let ψ := g.residueFieldMap y.val
    have e : Spec.map ψ ≫ X.fromSpecResidueField (g y.val) = Y.fromSpecResidueField y.val ≫ g :=
      g.SpecMap_residueFieldMap_fromSpecResidueField y.val
    have h := χ.restrict (baseFieldMap p x).hom ψ.hom (baseFieldMap_finite p x)
      (residueFieldMap_finite g y) (brauerPullback (X.fromSpecResidueField x.val) b)
    have hbase := baseFieldMap_comp g p y
    change _ = χ.value (baseFieldMap (g ≫ p) y).hom _ ((brauerPullback (Y.fromSpecResidueField y.val)).comp (brauerPullback g) b)
    rw [← brauerPullback_comp, ← e, brauerPullback_comp]
    simpa only [hbase, closedValue, AddMonoidHom.comp_apply, ZeroCycles.multiplicity, x, ψ] using h.symm
  | add z t hz ht => simp only [map_add, AddMonoidHom.add_apply, hz, ht]
  | neg y hy => simp only [map_neg, AddMonoidHom.neg_apply, hy]

private theorem value_congr {F : Type u} [Field F] {φ ψ : k →+* F} (e : φ = ψ) (hφ : φ.Finite) (hψ : ψ.Finite) :
    χ.value φ hφ = χ.value ψ hψ := by cases e; rfl

private theorem fieldValue {L : Type u} [Field L] (j : Spec (.of L) ⟶ Spec (.of k))
    [LocallyOfFiniteType j] (b : Brauer (Spec (.of L))) :
    evalCycle χ j (point (Localization.fieldPoint L)) b =
      χ.value (Spec.preimage j).hom ((IsFinite.SpecMap_iff _).1 (by
        rw [Spec.map_preimage]; exact isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance)) b := by
  let x := Localization.fieldPoint L
  let ψ := baseFieldMap (𝟙 (Spec (.of L))) x
  have one : fieldDegree ψ.hom = 1 := by
    exact_mod_cast (degree_point (𝟙 _) x).symm.trans (rationalPoint_degree (𝟙 _) (𝟙 _) (Category.id_comp _))
  have base : baseFieldMap j x = Spec.preimage j ≫ ψ := by
    apply Spec.map_injective
    simp only [baseFieldMap, ψ, Spec.map_preimage, Spec.map_comp, Category.comp_id]
  have h := χ.restrict (Spec.preimage j).hom ψ.hom (by
    apply (IsFinite.SpecMap_iff _).1; rw [Spec.map_preimage]
    exact isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance)
    (baseFieldMap_finite (𝟙 _) x) b
  rw [one, one_smul] at h
  have e : Spec.map ψ = (Spec (.of L)).fromSpecResidueField x.val := by simp [ψ, baseFieldMap]
  rw [evalCycle_point]
  change χ.value (baseFieldMap j x).hom _ (brauerPullback _ b) = _
  rw [value_congr χ (congrArg CommRingCat.Hom.hom base) _ (by exact (baseFieldMap_finite (𝟙 _) x).comp (by
    apply (IsFinite.SpecMap_iff _).1; rw [Spec.map_preimage]
    exact isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance))]
  rw [← e]
  exact h

/-- Evaluation of the point defined by an embedded finite field. -/
theorem eval_field_immersion {L : Type u} [Field L] (g : Spec (.of L) ⟶ X) [IsClosedImmersion g]
    (b : Brauer X) :
    evalCycle χ p (point (imagePoint g (Localization.fieldPoint L))) b =
      χ.value (Spec.preimage (g ≫ p)).hom ((IsFinite.SpecMap_iff _).1 (by
        rw [Spec.map_preimage]; exact isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance))
        (brauerPullback g b) := by
  have h := eval_pushforward χ p g (point (Localization.fieldPoint L)) b
  rw [pushforward_point, Localization.multiplicity_closedImmersion, one_smul, fieldValue] at h
  exact h

end
end ConjectureEGeometry.BrauerFibreTrace
