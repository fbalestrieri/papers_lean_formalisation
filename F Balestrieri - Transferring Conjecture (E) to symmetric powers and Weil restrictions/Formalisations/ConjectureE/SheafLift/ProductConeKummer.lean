import ConjectureE.SheafLift.FiniteProductKummer

/-! # Direct sum decomposition for any limiting product cone -/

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
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive direct_exact

open AuxiliaryProduct
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

theorem roots_bijective (i : X ⟶ Y) [IsIso i] (n r : ℕ) :
    Function.Bijective (rootsPullback i n r) := by
  have h (x : H Y n r) : rootsPullback (inv i) n r (rootsPullback i n r x) = x := by
    rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,IsIso.inv_hom_id,rootsPullback_id]
    rfl
  refine ⟨Function.LeftInverse.injective h, fun y => ⟨rootsPullback (inv i) n r y,?_⟩⟩
  rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,IsIso.hom_inv_id,rootsPullback_id]
  rfl

end
end ConjectureE.SheafLift.RootTrace
