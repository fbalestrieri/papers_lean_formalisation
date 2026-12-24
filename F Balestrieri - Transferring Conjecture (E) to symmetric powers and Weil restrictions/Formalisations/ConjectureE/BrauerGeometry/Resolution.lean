import Hironaka.Resolution.Algebraic.Kol07.Thm36.Theorem36Assembly
import Hironaka.Scheme.BlowUpSequence.CompositeBlowUp
import ConjectureE.BrauerGeometry.ResolutionTransport

/-! # Strong resolution by one blow-up in characteristic zero -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ConjectureE.BrauerGeometry.Resolution
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 930000
set_option maxRecDepth 3500

variable {X Y S : Scheme.{0}}
open Scheme.IdealSheafData

open Hironaka.Resolution

/-- Resolve an integral proper variety over a number field by a single blow-up.
The composite is an isomorphism over the smooth locus. -/
theorem strong {k : Type} [Field k] [NumberField k] (q : X ⟶ Spec (.of k)) [IsProper q]
    [IsIntegral X] :
    ∃ K : X.IdealSheafData, Smooth (K.blowUpπ ≫ q) ∧ IsIso (K.blowUpπ ∣_ q.smoothLocus) ∧
      Nonempty (Scheme.Opens.toScheme K.support.compl) := by
  letI : X.Over (Spec (.of k)) := ⟨q⟩
  haveI : LocallyOfFiniteType (X ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType q)
  haveI : QuasiCompact (X ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact q)
  haveI : IsSeparated (X ↘ Spec (.of k)) := inferInstanceAs (IsSeparated q)
  haveI : IsNoetherian X := q.isNoetherian_of_field
  have hx := isReducedEquidimensional_of_isIntegral (k := k) X
  let B := (BRFunctor k).seq X
  haveI : Smooth (B.composite ≫ q) := BR_smooth_last_of_class X hx
  haveI : IsIso (B.composite ∣_ q.smoothLocus) := BR_isIso_over_smoothLocus_of_class X hx
  obtain ⟨K,-,e,he,-⟩ := exists_blowUp_composite_iso B
  exact ⟨K,transport q B.composite
    ⟨genericPoint X,q.genericPoint_mem_smoothLocus_of_perfectField⟩ K e he⟩

end
end ConjectureE.BrauerGeometry.Resolution
