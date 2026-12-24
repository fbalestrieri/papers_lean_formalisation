import ConjectureE.BrauerGeometry.FibreComparisonRestriction
import ConjectureE.BrauerGeometry.FibreParallel

/-! # Uniqueness of weight-corrected comparison through common refinements -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber.Twist.Weight.Fibre
open SheafLift SheafLift.RootTrace Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {X Y Z : Scheme.{0}} {n : ℕ}
attribute [local instance] inverse_additive inverse_left
attribute [local instance] direct_right direct_additive

variable {f : Y ⟶ X} {z : Representative X n}

variable {F L K M : Type} [Field F] [Field L] [Field K] [Field M]
    [Algebra F L] [Algebra F K] [Algebra F M]
    {y : space F ⟶ X} {A : Trivialization y z} (E : Twisted z ⊤ 1)
    {P Q T U : Point A L}

/-- The comparison through a given common overobject, before proving independence. -/
def via (u : Arrow P T) (v : Arrow Q T) : Dual E P ≃ₗ[L] Dual E Q :=
  (u.restrict E).symm.trans (v.restrict E)

theorem via_restrict (u : Arrow P T) (v : Arrow Q T) (w : Dual E T) :
    via E u v (u.restrict E w) = v.restrict E w := by
  rw [via, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

theorem via_refine (u : Arrow P T) (v : Arrow Q T) (l : Arrow T U) (w : Dual E P) :
    via E (u.comp l) (v.comp l) w = via E u v w := by
  obtain ⟨a,rfl⟩ := ((u.comp l).restrict E).surjective w
  rw [via_restrict, Arrow.restrict_comp, Arrow.restrict_comp, via_restrict]

variable [IsAlgClosed L]

theorem Arrow.restrict_unique (u v : Arrow P Q) (w : Dual E Q) :
    u.restrict E w = v.restrict E w := by
  obtain ⟨R,l,a,ha⟩ := equalize u v
  obtain ⟨b,rfl⟩ := (l.restrict E).surjective w
  rw [← Arrow.restrict_comp, ← Arrow.restrict_comp, ← ha, Arrow.restrict_adjust]

theorem via_same_apex (u a : Arrow P T) (v b : Arrow Q T) (w : Dual E P) :
    via E u v w = via E a b w := by
  obtain ⟨c,rfl⟩ := (u.restrict E).surjective w
  rw [via_restrict, Arrow.restrict_unique E u a, via_restrict, Arrow.restrict_unique E v b]

theorem via_unique (u : Arrow P T) (v : Arrow Q T) (a : Arrow P U) (b : Arrow Q U)
    (w : Dual E P) : via E u v w = via E a b w := by
  obtain ⟨R,⟨s⟩,⟨t⟩⟩ := common T U
  rw [← via_refine E u v s,← via_refine E a b t]
  apply via_same_apex

end
end ConjectureE.Gabber.Twist.Weight.Fibre
