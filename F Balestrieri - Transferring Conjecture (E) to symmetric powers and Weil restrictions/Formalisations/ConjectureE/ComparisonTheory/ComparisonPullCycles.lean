import ConjectureE.ComparisonTheory.ComparisonDirect

/-! # Functoriality for cycles and their global representatives -/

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

def cyclesPull : (etaleInverseImage f).obj (cycles p K k) ⟶ cycles q L k :=
  kernel.lift (differential q L k)
    ((etaleInverseImage f).map (embed p K k) ≫ stagePull f hf a k) (by
      rw [Category.assoc,← differential_pull,← Functor.map_comp_assoc,embed,kernel.condition,
        Functor.map_zero,zero_comp])

theorem cyclesPull_embed :
    cyclesPull f hf a k ≫ embed q L k =
      (etaleInverseImage f).map (embed p K k) ≫ stagePull f hf a k :=
  kernel.lift_ι ..

theorem cyclesPull_at (j : D.left ⟶ U.left) (hj : j ≫ U.hom = D.hom ≫ f)
    (s : Sec (cycles p K k) U) :
    identify q L k D (SheafLift.pull f (cyclesPull f hf a k) j hj s) =
      (stageAlong j (test_square f hf j hj) a k).global (identify p K k U s) := by
  apply Subtype.ext
  exact (pull_map f _ _ _ _ (cyclesPull_embed f hf a k).symm j hj s).symm.trans
    (stagePull_at f hf a k j hj _)

theorem spill_pull :
    (etaleInverseImage f).map (spill p K k) ≫ cyclesPull f hf a (k+1) =
      stagePull f hf a k ≫ spill q L k := by
  apply (cancel_mono (embed q L (k+1))).mp
  rw [Category.assoc,cyclesPull_embed,← Functor.map_comp_assoc,spill_embed,
    Category.assoc,spill_embed,differential_pull]

theorem regular_pull (t : integers X ⟶ cycles p K k) :
    regular q L k (pullGlobal f (cyclesPull f hf a k) t) =
      (stageAlong f hf a k).global (regular p K k t) := by
  let i : (Brauer.topTest Y).left ⟶ (Brauer.topTest X).left := f
  have hi : i ≫ (Brauer.topTest X).hom = (Brauer.topTest Y).hom ≫ f :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  change transportReg q (Category.id_comp q) L k (identify q L k (Brauer.topTest Y)
    (value (pullGlobal f (cyclesPull f hf a k) t) (Brauer.topTest Y))) = _
  rw [← pull_value f _ t i hi, cyclesPull_at]
  exact transport_map p (Category.id_comp p) (Category.id_comp q) f hf
    (test_square f hf i hi) a k _

end Comparison

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
