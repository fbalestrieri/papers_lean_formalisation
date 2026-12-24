import ConjectureE.SheafLift.ProductEvaluation

/-! # Geometric and arithmetic restrictions of normalized product classes -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
local notation "μ" => KummerSequence.rootsOfUnity
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive direct_exact

variable {k : Type} [Field k] [IsAlgClosed k] {p : X ⟶ space k} {q : Y ⟶ space k}
  {i : T ⟶ X} {f : T ⟶ Y} (sq : IsPullback i f p q)
  (x : RationalPoint p) (y : RationalPoint q)

theorem cross_zero (z : H X n 2) :
    rootsPullback (slice sq x) n 2 (rootsPullback i n 2 z) = 0 := by
  have he : rootsPullback x.val n 2 z = 0 :=
    (Brauer.higher_cohomology_zero k (μ (space k) n) 1).elim _ _
  rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,slice_fst,rootsPullback_comp,
    AddMonoidHom.comp_apply,he,map_zero]

omit [IsAlgClosed k] in
theorem same (z : H Y n 2) :
    rootsPullback (slice sq x) n 2 (rootsPullback f n 2 z) = z := by
  rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,slice_snd,
    rootsPullback_id,AddMonoidHom.id_apply]

end
end ConjectureE.SheafLift.RootTrace
