import ConjectureE.Core.Localization

/-! # Marked points of proper schemes and their Chow classes over extensions -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ConjectureEGeometry.WeilEvaluation
namespace ConjectureE
open ZeroCycle
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {C X : Scheme.{0}} (s : C ⟶ Spec (.of k)) (p : X ⟶ Spec (.of k))
    [IsProper s] [IsProper p]

/-- A rational point over the structural field. -/
abbrev RationalPoint (p : X ⟶ Spec (.of k)) := { x : Spec (.of k) ⟶ X // x ≫ p = 𝟙 _ }

namespace RationalPoint

def cls (x : RationalPoint p) : CH0 p := CH0.mk p (sectionCycle p x.val x.property)

theorem degree (x : RationalPoint p) : CH0.degree p (cls p x) = 1 :=
  degree_sectionCycle p x.val x.property

def image (j : C ⟶ X) (hj : j ≫ p = s) (x : RationalPoint s) : RationalPoint p :=
  ⟨x.val ≫ j,by rw [Category.assoc,hj,x.property]⟩

theorem push (j : C ⟶ X) [LocallyOfFiniteType j] (hj : j ≫ p = s) (x : RationalPoint s) :
    CH0.push s p j hj (cls s x) = cls p (image s p j hj x) := by
  letI := LocallyOfFiniteType.jacobsonSpace p
  rw [cls,CH0.push_mk,sectionCycle,push_fieldCycle s p j hj]
  rfl

theorem push_division (j : C ⟶ X) (hj : j ≫ p = s) (x y : RationalPoint s) (n : ℕ)
    (div : ∃ z, cls s x - cls s y = n • z) :
    ∃ z, cls p (image s p j hj x) - cls p (image s p j hj y) = n • z := by
  haveI : LocallyOfFiniteType (j ≫ p) := by rw [hj]; infer_instance
  haveI := locallyOfFiniteType_of_comp j p
  obtain ⟨z,hz⟩ := div
  exact ⟨CH0.push s p j hj z,by rw [← push,← push,← map_sub,hz,map_nsmul]⟩

open ConjectureEGeometry in
theorem section_point (x : RationalPoint p) :
    sectionCycle p x.val x.property =
      ZeroCycles.point (ZeroCycles.rationalClosedPoint p x.val x.property) := by
  letI := LocallyOfFiniteType.jacobsonSpace p
  haveI : IsClosedImmersion (x.val ≫ p) := by rw [x.property]; infer_instance
  letI := IsClosedImmersion.of_comp x.val p
  change ZeroCycles.pushforward x.val (ZeroCycles.point _) = ZeroCycles.point _
  rw [ZeroCycles.pushforward_point, ZeroCycles.Localization.multiplicity_closedImmersion, one_smul]
  exact congrArg ZeroCycles.point (Subtype.ext (congrArg x.val (Subsingleton.elim _ _)))

variable (E : Type) [Field E] [Algebra k E]

def extend (x : RationalPoint p) : RationalPoint (structureMap E p) :=
  ⟨liftPoint p (toBase k E ≫ x.val) (by rw [Category.assoc,x.property,Category.comp_id]),
    pullback.lift_snd ..⟩

theorem extend_cls [CharZero k] (x : RationalPoint p) :
    cls (structureMap E p) (extend p E x) = CH0.scalarExtension E p (cls p x) := by
  unfold cls
  rw [CH0.scalarExtension_mk,baseChange_eq_localize,section_point,section_point]
  exact congrArg (CH0.mk _) (localize_rational E p x.val x.property).symm

end RationalPoint

end
end ConjectureE
