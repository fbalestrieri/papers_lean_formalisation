import ConjectureE.BrauerGeometry.WeightAdjustment
import ConjectureE.BrauerGeometry.WeightOfVanish

/-! # Vanishing of the Brauer pullback and weight-one trivializations -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber.Twist.Weight
open SheafLift SheafLift.RootTrace Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {X Y Z : Scheme.{0}} {n : ℕ}
local notation "G" => multiplicativeGroup
attribute [local instance] inverse_additive inverse_left
attribute [local instance] direct_right direct_additive

variable {f : Y ⟶ X} {z : Representative X n}

variable {C D E F : Chart f z} {T V W : Y.Etale}
namespace Trivialization
variable (L : Trivialization f z)

theorem lifts (L : Trivialization f z) :
    Lifts (G Y) (value (record f z) (Brauer.topTest Y)) := by
  choose P s hP using L.enough
  let v (i : Y) : (P i).U.test ⟶ Brauer.topTest Y :=
    MorphismProperty.Over.homMk (P i).U.map (Category.comp_id _)
  have hc : Covers v := fun i => ⟨i,hP i⟩
  obtain ⟨b,hb⟩ := L.adjust_cover P s
  let a (i : Y) := (P i).prim - atTest (step (G Y)) _ (b i)
  obtain ⟨w,hw⟩ := glue_cover v hc a (by
    intro T i j u t _
    have h := L.step_difference (s i) (s j) u t
    rw [← hb,map_sub] at h
    dsimp only [a]
    rw [map_sub,map_sub,← natural,← natural]
    linear_combination (norm := abel) -h)
  refine ⟨w,eq_cover v hc (fun i => ?_)⟩
  rw [← natural,hw,res_value]
  unfold a
  rw [map_sub,last_zero,sub_zero,Chart.last_prim]

end Trivialization

/-- A Brauer class represented by a degree-two Kummer cocycle vanishes
after pullback precisely when the pulled-back twisted probes admit local
frames with weight-one transition units. No finiteness, smoothness or
separation assumption on the morphism is needed. -/
theorem vanish_iff (f : Y ⟶ X) (z : Representative X n) (hn : 0 < n) :
    brauerPullback f (kummerBrauer X n hn (classOf.{0} z)) = 0 ↔
      Nonempty (Trivialization f z) := by
  refine ⟨of_vanish f z hn,?_⟩
  rintro ⟨L⟩
  exact (vanishing f z hn).mpr L.lifts

end
end ConjectureE.Gabber.Twist.Weight
