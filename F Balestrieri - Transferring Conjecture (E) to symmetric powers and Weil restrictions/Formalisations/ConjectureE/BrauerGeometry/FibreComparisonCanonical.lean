import ConjectureE.BrauerGeometry.FibreComparisonApex
import ConjectureE.BrauerGeometry.FibreComparisonChange

/-! # Canonical comparison of tagged fibres over algebraically closed fields -/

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

variable [IsAlgClosed L]

/-- The canonical identification, independent of the choice of common refinement. -/
def compare (P Q : Point A L) : Dual E P ≃ₗ[L] Dual E Q :=
  via E (common P Q).choose_spec.1.some (common P Q).choose_spec.2.some

theorem compare_via (u : Arrow P T) (v : Arrow Q T) (w : Dual E P) :
    compare E P Q w = via E u v w :=
  via_unique E _ _ u v w

theorem compare_restrict (u : Arrow P T) (v : Arrow Q T) (w : Dual E T) :
    compare E P Q (u.restrict E w) = v.restrict E w := by
  rw [compare_via E u v,via_restrict]

theorem compare_self (P : Point A L) (w : Dual E P) : compare E P P w = w := by
  simpa only [Arrow.restrict_id] using compare_restrict E (Arrow.ident P) (Arrow.ident P) w

theorem compare_comp (P Q T : Point A L) (w : Dual E P) :
    compare E Q T (compare E P Q w) = compare E P T w := by
  obtain ⟨R,⟨u⟩,⟨v⟩⟩ := common P Q
  obtain ⟨S,⟨a⟩,⟨b⟩⟩ := common R T
  obtain ⟨c,rfl⟩ := ((u.comp a).restrict E).surjective w
  rw [compare_restrict E (u.comp a) (v.comp a),
      compare_restrict E (v.comp a) b,compare_restrict E (u.comp a) b]

theorem compare_change [IsAlgClosed K] (P Q : Point A L) (i : L →ₐ[F] K) (w : Dual E P) :
    compare E (P.extend i) (Q.extend i) (change E P i w) = change E Q i (compare E P Q w) := by
  obtain ⟨R,⟨u⟩,⟨v⟩⟩ := common P Q
  obtain ⟨c,rfl⟩ := (u.restrict E).surjective w
  rw [← Arrow.restrict_change, compare_restrict E (u.extend i) (v.extend i),
    compare_restrict E u v, Arrow.restrict_change]

end
end ConjectureE.Gabber.Twist.Weight.Fibre
