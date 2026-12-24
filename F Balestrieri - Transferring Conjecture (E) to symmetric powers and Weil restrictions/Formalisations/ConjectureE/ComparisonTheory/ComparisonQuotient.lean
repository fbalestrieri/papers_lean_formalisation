import ConjectureE.ComparisonTheory.ComparisonCycles

/-! # Cycle quotients and their first comparison monomorphism -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 3500

namespace Jet.Analytification

open Topology Filter CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ConjectureEGeometry ComplexPoints AuxiliaryTopology Hypersurface
open ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
open ConjectureE.SheafLift

namespace Comparison

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {U V W : X.Etale} {n m k r : ℕ}

open Godement

variable {K L M : Type} [AddCommGroup K] [AddCommGroup L] [AddCommGroup M]

variable (p : X ⟶ Spec CField)

variable [Smooth p] (K : Type) [AddCommGroup K] (k : ℕ)

def quotientRow : ShortComplex (Ab X) := ShortComplex.mk (embed p K k) _
  (cokernel.condition (embed p K k))

abbrev quotient := cokernel (embed p K k)

abbrev descend := cokernel.π (embed p K k)

abbrev includeQ := cokernel.desc (embed p K k) (spill p K k) (embed_spill p K k)

theorem descend_include : descend p K k ≫ includeQ p K k = spill p K k :=
  cokernel.π_desc _ _ _

theorem row_exact : (quotientRow p K k).ShortExact where
  mono_f := inferInstanceAs (Mono (embed p K k))
  exact := ShortComplex.exact_cokernel _
  epi_g := inferInstanceAs (Epi (descend p K k))

theorem spill_exact :
    (ShortComplex.mk (embed p K k) (spill p K k) (embed_spill p K k)).Exact := by
  apply sec_exact
  · exact atTest_injective (embed p K k)
  intro U s hs
  change atTest (spill p K k) U s = 0 at hs
  apply (sec_kernel p K k U s).mp
  rw [← spill_embed]
  change atTest (embed p K (k+1)) U (atTest (spill p K k) U s) = 0
  rw [hs,map_zero]

instance includeQ_mono : Mono (includeQ p K k) :=
  (spill_exact p K k).mono_cokernelDesc

end Comparison

end Jet.Analytification

end
end ConjectureE.GeometricCohomology
