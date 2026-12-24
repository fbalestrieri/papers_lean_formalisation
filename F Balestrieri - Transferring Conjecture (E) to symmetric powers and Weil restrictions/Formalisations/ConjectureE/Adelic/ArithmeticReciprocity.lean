import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Brauer.HasseNoether
import ConjectureE.Adelic.CanonicalInvariants

/-! # The Brauer–Hasse–Noether sequence on the étale Brauer groups -/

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

/-- The Brauer–Hasse–Noether sequence with the local degree conventions of a proper scheme. -/
theorem field_sequence {X : Scheme.{0}} (p : X ⟶ Spec (.of k)) [IsProper p] :
    FieldSequence (degrees p) (fieldInvariant (canonical k)) :=
  of_directSum (placeBrauerInvariant k) (ClassFieldTheory.Brauer.localization k) localization_coordinate
    p (toContinuous_injective k) (placeBrauerInvariant_injective k)
    (fun v => (finitePlaceBrauerInvariantEquiv k v).surjective) real_invariant_range
    (brauerHasseNoether k).1 (localization_range_eq_sumLocalInv_ker k)

end Arithmetic
end
end ConjectureE.Adelic
