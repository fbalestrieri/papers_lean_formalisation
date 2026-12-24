import ConjectureEGeometry.ChowNonreducedPullback
import ConjectureEGeometry.ChowRamifiedClosedBaseChange
import ConjectureEGeometry.ChowPushforward

/-! # Finite flat pullback on the Chow group of zero-cycles

Applying the weighted principal-divisor formula to the inverse image of
each embedded curve proves that the pullback of cycles descends modulo
rational equivalence. The multiplicities of ramified fibres and nonreduced
generic components both enter the argument.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ConjectureEGeometry.PrincipalOrders ConjectureEGeometry.PrincipalBaseChange
open ConjectureEGeometry.ZeroCycles ConjectureEGeometry.Chow
namespace ConjectureEGeometry.FlatCurvePullback
noncomputable section
universe u

variable {X Y : Scheme.{u}} (p : Y ⟶ X) [IsFinite p] [Flat p]

/-- Every embedded-curve generator of rational equivalence pulls back to zero in CH₀. -/
theorem pull_embedded_principal (C : EmbeddedCurve X) (q : C.curve.scheme.functionFieldˣ) :
    classOf Y (pullCycles p (pushforward C.inclusion (principalDivisor C.curve q))) = 0 := by
  let g := pullback.fst C.inclusion p
  let i := pullback.snd C.inclusion p
  letI : IsFinite g := MorphismProperty.pullback_fst _ _ inferInstance
  letI : Flat g := MorphismProperty.pullback_fst _ _ inferInstance
  letI : IsClosedImmersion i := MorphismProperty.pullback_snd _ _ inferInstance
  rw [pull_closed_push C.inclusion p g i (.of_hasPullback _ _)]
  change closedPushforward i (classOf _ (pullCycles g (principalDivisor C.curve q))) = 0
  rw [class_pull_principalDivisor_weighted, map_zero]

/-- Pullback of Chow classes under a finite flat morphism, defined on actual schemes. -/
def chowPullback : CH0 X →+ CH0 Y :=
  QuotientAddGroup.lift _ ((classOf Y).comp (pullCycles p))
    ((ChowPushforward.kills_relations_iff _).mpr (pull_embedded_principal p))

end
end ConjectureEGeometry.FlatCurvePullback
