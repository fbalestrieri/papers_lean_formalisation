import ConjectureEGeometry.MarkedIncidenceClosure
import ConjectureEGeometry.ChowComponentMultiplicity

/-! # Height in the specialization order under closed immersions

A closed immersion lifts every specialization of an image point. It therefore
preserves the dimension of the closure of a point.
-/
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Order
namespace ConjectureEGeometry.CorrespondenceCycles
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false

variable (W : Scheme.{u}) [IsIntegral W] [IsNoetherian W]

section FiniteDimension
open PrincipalBaseChange
attribute [local instance] specializationOrder

/-- A closed immersion preserves the dimension of the closure of each
point. All specializations of an image point lift through the closed map. -/
theorem closed_height {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (z : Z) :
    Order.height (i z) = Order.height z := by
  apply Eq.symm
  apply Order.height_eq_of_strictMono i
  · intro a b hab
    exact lt_of_le_of_ne (i.continuous.specialization_monotone hab.le)
      (fun he => hab.ne (i.isClosedEmbedding.injective he))
  · intro a b hb
    obtain ⟨a',hs,ha⟩ := i.isClosedMap.specializingMap (Scheme.le_iff_specializes.mp hb.le)
    exact ⟨a',lt_of_le_of_ne (Scheme.le_iff_specializes.mpr hs) (fun h => hb.ne (ha.symm.trans (congrArg i h))),ha⟩

end FiniteDimension

end
end ConjectureEGeometry.CorrespondenceCycles
