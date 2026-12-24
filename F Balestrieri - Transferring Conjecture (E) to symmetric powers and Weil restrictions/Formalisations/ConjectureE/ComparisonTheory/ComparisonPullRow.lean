import ConjectureE.ComparisonTheory.ComparisonPullCycles

/-! # Base change of the analytic comparison rows -/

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

open ConjectureE.SheafLift.Boundary LowDegree RootTrace

attribute [local instance] inverse_additive inverse_left

variable (f : Y ⟶ X) (hf : f ≫ p = q) (a : K →+ L) (k : ℕ) {D E : Y.Etale}

variable [Smooth p] [Smooth q]

def quotientCofork : CokernelCofork ((etaleInverseImage f).map (embed p K k)) :=
  CokernelCofork.ofπ (stagePull f hf a k ≫ descend q L k) (by
    rw [← Category.assoc,← cyclesPull_embed,Category.assoc,descend,cokernel.condition,comp_zero])

def quotientPull : (etaleInverseImage f).obj (quotient p K k) ⟶ quotient q L k :=
  ((row_exact p K k).map_of_exact (etaleInverseImage f)).gIsCokernel.desc
    (quotientCofork f hf a k)

theorem descend_pull :
    (etaleInverseImage f).map (descend p K k) ≫ quotientPull f hf a k =
      stagePull f hf a k ≫ descend q L k :=
  ((row_exact p K k).map_of_exact (etaleInverseImage f)).gIsCokernel.fac
    (quotientCofork f hf a k) WalkingParallelPair.one

theorem includeQ_pull :
    (etaleInverseImage f).map (includeQ p K k) ≫ cyclesPull f hf a (k+1) =
      quotientPull f hf a k ≫ includeQ q L k := by
  apply (cancel_epi ((etaleInverseImage f).map (descend p K k))).mp
  rw [← Functor.map_comp_assoc,descend_include,spill_pull,← Category.assoc,
    descend_pull,Category.assoc,descend_include]

def rowPull : (quotientRow p K k).map (etaleInverseImage f) ⟶ quotientRow q L k where
  τ₁ := cyclesPull f hf a k
  τ₂ := stagePull f hf a k
  τ₃ := quotientPull f hf a k
  comm₁₂ := cyclesPull_embed f hf a k
  comm₂₃ := (descend_pull f hf a k).symm

end Comparison

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
