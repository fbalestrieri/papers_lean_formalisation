import ConjectureE.SheafLift.LowDegreeDescent

/-! # Testing the first boundary by cohomological pullback -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Boundary
open LowDegree
open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 720000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
local notation "μ" => KummerSequence.rootsOfUnity
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

open TopologicalSpace
variable {k : Type} [Field k] [CharZero k]

variable {j : X ⟶ Y} {p : T ⟶ Y} {e : S ⟶ T} {s : S ⟶ X}
  (h : s ≫ j = e ≫ p) {A A' : Ab X} {B B' : Ab S}

theorem pull_first (s : S ⟶ X) (z : integers X ⟶ nextObj (μ X n)) :
    rootsPullback s n 1 (shift (Ext.mk₀.{0} z)) =
      shift (Ext.mk₀.{0} (pullGlobal s (mapNext _ (inverseImageRoots s n)) z)) := by
  change extPost (extPre ((inverseImageConstant s).inv.app Z)
    ((shift (Ext.mk₀.{0} z)).mapExactFunctor (etaleInverseImage s))) (inverseImageRoots s n) = _
  rw [← pre_post,shift_map,Ext.mapExactFunctor_mk₀,extPost,Ext.mk₀_comp_mk₀]
  unfold extPre shift
  rw [← Ext.comp_assoc _ _ _ rfl rfl rfl,Ext.mk₀_comp_mk₀]

end
end ConjectureE.SheafLift.Boundary
