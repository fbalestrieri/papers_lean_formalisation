import ConjectureE.ZeroCycle.ScalarPush
import ConjectureEGeometry.WeilRationalPoints

/-!
# Scalar extension of the parameter line and its fibres

The two presentations of the line over L are canonically isomorphic.
We compute the pullback of a fibre in terms of the map to Spec L[T].
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry ConjectureEGeometry.FlatCurvePullback
open scoped Polynomial
noncomputable section

namespace ConjectureE.Family
open ZeroCycle
universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L]
attribute [local instance] line_ft at_closed Polynomial.algebra

def lineIso : line L ≅ extended L (lineBase K) := (line_cartesian K L).flip.isoPullback

theorem lineIso_snd : (lineIso K L).hom ≫ structureMap L (lineBase K) = lineBase L :=
  (line_cartesian K L).flip.isoPullback_hom_snd

theorem lineIso_fst : (lineIso K L).hom ≫ projection L (lineBase K) = parameter K L[X] :=
  (line_cartesian K L).flip.isoPullback_hom_fst

theorem lineIso_inv_base : (lineIso K L).inv ≫ lineBase L = structureMap L (lineBase K) := by
  rw [Iso.inv_comp_eq, lineIso_snd]

variable {K}

theorem atCycle_rational (t : K) :
    atCycle t = ZeroCycles.point (ZeroCycles.rationalClosedPoint (lineBase K) (atMap t)
      (at_base t)) := by
  change ZeroCycles.pushforward (atMap t) (ZeroCycles.point _) = _
  rw [ZeroCycles.pushforward_point, ZeroCycles.Localization.multiplicity_closedImmersion,
    one_smul]
  exact congrArg ZeroCycles.point (Subtype.ext (congrArg (atMap t) (Subsingleton.elim _ _)))

theorem atMap_scalar (t : K) :
    atMap (algebraMap K L t) ≫ (lineIso K L).hom =
      WeilEvaluation.scalarPoint L (lineBase K) (atMap t) (at_base t) := by
  apply pullback.hom_ext
  · change _ ≫ projection L (lineBase K) = _ ≫ projection L (lineBase K)
    rw [Category.assoc, lineIso_fst, (at_cartesian K L t).w]
    exact (WeilEvaluation.scalarPoint_projection L (lineBase K) (atMap t) (at_base t)).symm
  · change _ ≫ structureMap L (lineBase K) = _ ≫ structureMap L (lineBase K)
    rw [Category.assoc, lineIso_snd, at_base]
    exact (WeilEvaluation.scalarPoint_structure L (lineBase K) (atMap t) (at_base t)).symm

theorem baseChange_atCycle [CharZero K] (t : K) :
    baseChange L (lineBase K) (atCycle t) =
      ZeroCycles.pushforward (lineIso K L).hom (atCycle (algebraMap K L t)) := by
  rw [baseChange_eq_localize, atCycle_rational, atCycle_rational]
  erw [WeilEvaluation.localize_rational L (lineBase K) (atMap t) (at_base t),
    WeilEvaluation.push_rational (lineBase L) _ _ _ _ (lineIso_snd K L)]
  apply congrArg ZeroCycles.point
  apply Subtype.ext
  exact congrArg (fun m : Spec (.of L) ⟶ extended L (lineBase K) =>
    m (IsLocalRing.closedPoint L)) (atMap_scalar L t).symm

variable {Z : Scheme.{u}} (f : Z ⟶ line K) [IsFinite f] [Flat f]

abbrev scalarMap : extended L (f ≫ lineBase K) ⟶ extended L (lineBase K) :=
  extendMap L (f ≫ lineBase K) (lineBase K) f rfl

omit [Flat f] in
theorem scalar_finite : IsFinite (scalarMap L f) :=
  MorphismProperty.of_isPullback (extendMap_square L _ _ f rfl).flip inferInstance

omit [IsFinite f] in
theorem scalar_flat : Flat (scalarMap L f) :=
  MorphismProperty.of_isPullback (extendMap_square L _ _ f rfl).flip inferInstance

attribute [local instance] scalar_finite scalar_flat

abbrev scalarParameter : extended L (f ≫ lineBase K) ⟶ line L :=
  scalarMap L f ≫ (lineIso K L).inv

omit [IsFinite f] [Flat f] in
theorem scalarParameter_base :
    scalarParameter L f ≫ lineBase L = structureMap L (f ≫ lineBase K) := by
  rw [scalarParameter, Category.assoc, lineIso_inv_base]
  exact extendMap_snd L _ _ f rfl

theorem baseChange_pull [CharZero K] (z : ZeroCycle (line K)) :
    baseChange L (f ≫ lineBase K) (pullCycles f z) =
      pullCycles (scalarMap L f) (baseChange L (lineBase K) z) := by
  rw [baseChange_eq_localize, baseChange_eq_localize]
  exact (pullCycles_localize L f (lineBase K) z).symm

theorem baseChange_parameter_fiber [CharZero K] (t : K) :
    baseChange L (f ≫ lineBase K) (pullCycles f (atCycle t)) =
      pullCycles (scalarParameter L f) (atCycle (algebraMap K L t)) := by
  have pb : IsPullback (scalarParameter L f) (𝟙 _) (lineIso K L).hom (scalarMap L f) :=
    IsPullback.of_vert_isIso ⟨by simp [scalarParameter]⟩
  rw [baseChange_pull, baseChange_atCycle, pull_closed_push _ _ _ _ pb,
    ZeroCycles.pushforward_id]
  rfl

end ConjectureE.Family
