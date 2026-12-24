import ConjectureE.ComparisonTheory.ComparisonPullShift
import ConjectureE.ComparisonTheory.ComparisonDegrees

/-! # The natural étale analytic edge map -/

namespace ConjectureE.GeometricCohomology
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000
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

def analyticPull : (coeff p K).H k →+ (coeff q L).H k :=
  (System.constantMap (overMap_continuous f hf) a).map (overMap_continuous f hf) k

theorem regular_class_natural (s : integers X ⟶ cycles p K k) :
    (coeff q L).cls k (regular q L k (pullGlobal f (cyclesPull f hf a k) s)) =
      analyticPull f hf a k ((coeff p K).cls k (regular p K k s)) := by
  rw [regular_pull]
  rfl

theorem quotientClass_natural (s : Sheaf.H.{0} (quotient p K k) 0) :
    quotientClass q L k (pullClass f (quotientPull f hf a k) s) =
      analyticPull f hf a (k+1) (quotientClass p K k s) := by
  obtain ⟨t,rfl⟩ := Ext.addEquiv₀.symm.surjective s
  change quotientClass q L k (pullClass f _ (Ext.mk₀ t)) =
    analyticPull f hf a (k+1) (quotientClass p K k (Ext.mk₀ t))
  rw [pullClass_zero,quotientClass_mk,quotientClass_mk,← regular_class_natural]
  have he : pullGlobal f (quotientPull f hf a k) t ≫ includeQ q L k =
      pullGlobal f (cyclesPull f hf a (k+1)) (t ≫ includeQ p K k) := by
    unfold pullGlobal
    rw [Functor.map_comp,Category.assoc,Category.assoc,Category.assoc,includeQ_pull]
  rw [he]

theorem edge_natural (s : Sheaf.H.{0} (cycles p K k) 1) :
    edge q L k (pullClass f (cyclesPull f hf a k) s) =
      analyticPull f hf a (k+1) (edge p K k s) := by
  obtain ⟨t,rfl⟩ := delta_surj p K k 0 s
  rw [delta_natural,edge_delta,edge_delta,quotientClass_natural]

theorem advance_natural (r j : ℕ) (e : j+(r+1) = k) (s : Sheaf.H.{0} (cycles p K j) (r+1)) :
    advance q L k r j e (pullClass f (cyclesPull f hf a j) s) =
      analyticPull f hf a k (advance p K k r j e s) := by
  induction r generalizing j with
  | zero =>
    subst k
    exact edge_natural f hf a j s
  | succ r ih =>
    obtain ⟨t,rfl⟩ := delta_surj p K j (r+1) s
    rw [delta_natural,advance_delta,advance_delta,← includeQ_class]
    exact ih _ _ _

theorem analytical_natural (s : Sheaf.H.{0} (cycles p K 0) k) :
    analytical q L k (pullClass f (cyclesPull f hf a 0) s) =
      analyticPull f hf a k (analytical p K k s) := by
  cases k with
  | zero =>
    obtain ⟨t,rfl⟩ := Ext.addEquiv₀.symm.surjective s
    change analytical q L 0 (pullClass f _ (Ext.mk₀ t)) = _
    rw [pullClass_zero]
    change (coeff q L).cls 0 (regular q L 0 (Ext.addEquiv₀ (Ext.mk₀ _))) =
      analyticPull f hf a 0 ((coeff p K).cls 0 (regular p K 0 (Ext.addEquiv₀ (Ext.mk₀ t))))
    rw [show ∀ {A : Ab X} (u : integers X ⟶ A), Ext.addEquiv₀ (Ext.mk₀.{0} u) = u from
      fun _ => Ext.addEquiv₀.apply_symm_apply _,show ∀ {B : Ab Y} (u : integers Y ⟶ B),
      Ext.addEquiv₀ (Ext.mk₀.{0} u) = u from fun _ => Ext.addEquiv₀.apply_symm_apply _]
    exact regular_class_natural f hf a 0 t
  | succ r => exact advance_natural f hf a _ _ _ _ _

end Comparison

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
