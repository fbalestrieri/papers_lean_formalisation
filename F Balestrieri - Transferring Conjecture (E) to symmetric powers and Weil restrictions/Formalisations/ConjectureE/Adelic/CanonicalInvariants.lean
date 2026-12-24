import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Brauer.InvariantSum
import ConjectureE.SheafLift.FieldEquivalence

/-! # Arithmetic local invariant maps on the étale Brauer groups -/

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ConjectureEGeometry.EtaleBrauer
open ClassFieldTheory.Brauer
namespace ConjectureE.Adelic
open ZeroCycle Lifting SheafLift SheafLift.FieldCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 850000
set_option maxRecDepth 3500

namespace Arithmetic
variable {k : Type} [Field k] [NumberField k]

open scoped DirectSum Classical

/-- The arithmetic invariant, using the designated local field at each place. -/
def canonical (k : Type) [Field k] [NumberField k] : LocalInvariants k :=
  invariants (placeBrauerInvariant k)

theorem canonical_injective (v : ConjectureE.Place k) :
    Function.Injective (canonical k v) :=
  invariants_injective _ (placeBrauerInvariant_injective k) v

theorem localization_coordinate (b : ClassFieldTheory.Brauer.Br k) (w : Index k) :
    ClassFieldTheory.Brauer.localization k b w = ClassFieldTheory.Brauer.restrict (inclusion w) b := by
  rw [localization_apply]
  cases w <;> rfl

theorem real_invariant_range (w : InfinitePlace k) (hw : w.IsReal) (t : QModZ)
    (ht : (2 : ℕ) • t = 0) : t ∈ (placeBrauerInvariant k (.inr w)).range := by
  simpa only [placeBrauerInvariant, dif_pos hw] using
    (mem_range_realPlaceBrauerInvariant_iff hw t).mpr ht

end Arithmetic
end
end ConjectureE.Adelic
