import ConjectureE.ComparisonTheory.ComparisonMap
import ConjectureE.ComparisonTheory.ComparisonNatural
import ConjectureE.ComparisonTheory.ComparisonPullRoots

/-! # Finite coefficient comparison commutes with pullback -/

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

local notation "μ" => KummerSequence.rootsOfUnity
variable [NeZero n] [NeZero m]

open Lefschetz.Analytic Node Node.Cohomology

variable [IsSeparated p] [QuasiCompact p] [IsSeparated q] [QuasiCompact q]

theorem betti_natural (b : μ X n ⟶ μ X m) (φ : ZMod n →+* ZMod m)
    (h : ∀ (U : X.Etale) (g : ZMod n),
      atTest b U (labels p (primitive n) U g) = labels p (primitive m) U (φ g))
    (s : RootTrace.H X n k) :
    betti q m k (rootsPullback f m k (extPost s b)) =
      induced (push (analyticMap f hf)) φ k (betti p n k s) := by
  have he : extPost (rootsPullback f m k (extPost s b)) (rootsToZero q m) =
      pullClass f (cyclesPull f hf φ.toAddMonoidHom 0) (extPost s (rootsToZero p n)) := by
    change extPost (pullClass f (inverseImageRoots f m) (extPost s b)) _ = _
    rw [pullClass,pullClass,map_post,map_post,pre_post,pre_post,post_post,post_post,post_post,
      rootMove f hf b φ.toAddMonoidHom h,Category.assoc]
  rw [betti_apply,betti_apply,he,analytical_natural]
  exact compare_natural (ZMod n) k f hf φ _

theorem betti_pull (n k : ℕ) [NeZero n] (s : RootTrace.H X n k) :
    betti q n k (rootsPullback f n k s) =
      restrict (analyticMap f hf) (ZMod n) k (betti p n k s) := by
  have h := betti_natural f hf k (𝟙 (μ X n)) (RingHom.id _) (fun _ _ => rfl) s
  rw [extPost,Ext.comp_mk₀_id] at h
  exact h

end Comparison

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
