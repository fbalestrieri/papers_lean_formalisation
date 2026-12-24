import ConjectureE.ComparisonTheory.ComparisonDegrees
import ConjectureE.ComparisonTheory.ComparisonKummer

/-! # Finite coefficient étale to singular comparison via analytic cycles -/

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

open ConjectureE.ComparisonTheory Lefschetz.Analytic Node Node.Cohomology

variable [Smooth p] (n k : ℕ) [NeZero n]

def useRoots : RootTrace.H X n k ≃+ Sheaf.H.{0} (cycles p (ZMod n) 0) k where
  toFun s := extPost s (rootsToZero p n)
  invFun s := extPost s (inv (rootsToZero p n))
  left_inv t := by
    change extPost (extPost t _) _ = t
    rw [post_post,IsIso.hom_inv_id,extPost,Ext.comp_mk₀_id]
  right_inv t := by
    change extPost (extPost t _) _ = t
    rw [post_post,IsIso.inv_hom_id,extPost,Ext.comp_mk₀_id]
  map_add' _ _ := Ext.add_comp ..

variable [IsSeparated p] [QuasiCompact p]

/-- Comparison from étale Kummer cohomology to singular cohomology in
the generator exp(2πi/n). It is defined in every degree with no
effaceability assumption. -/
def betti : RootTrace.H X n k →+ Singular (points p) (ZMod n) k :=
  (compare p (ZMod n) k).toAddMonoidHom.comp
    ((analytical p (ZMod n) k).comp (useRoots p n k).toAddMonoidHom)

theorem betti_apply (t : RootTrace.H X n k) :
    betti p n k t =
      compare p (ZMod n) k (analytical p (ZMod n) k (extPost t (rootsToZero p n))) := rfl

theorem betti_injective (h : Effaceable p n (k-1)) : Function.Injective (betti p n k) := by
  intro s t e
  apply (useRoots p n k).injective
  exact analytical_injective p k h ((compare p (ZMod n) k).injective e)

theorem betti_surjective (h : Effaceable p n k) : Function.Surjective (betti p n k) := by
  intro s
  obtain ⟨t,rfl⟩ := (compare p (ZMod n) k).surjective s
  obtain ⟨z,rfl⟩ := analytical_surjective p k h t
  obtain ⟨u,rfl⟩ := (useRoots p n k).surjective z
  exact ⟨u,rfl⟩

theorem betti_bijective (h : Effaceable p n k) : Function.Bijective (betti p n k) :=
  ⟨betti_injective p n k (h.mono (Nat.sub_le _ _)),betti_surjective p n k h⟩

end Comparison

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
