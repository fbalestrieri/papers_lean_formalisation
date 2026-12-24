import ConjectureE.ComparisonTheory.ComparisonPullRow
import ConjectureE.ComparisonTheory.ComparisonShift

/-! # Naturality of the dimension shifts in étale cohomology -/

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

def pullClass {F : Ab X} {G : Ab Y} (u : (etaleInverseImage f).obj F ⟶ G)
    (s : Sheaf.H.{0} F r) : Sheaf.H.{0} G r :=
  extPost (extPre ((inverseImageConstant f).inv.app Z)
    (s.mapExactFunctor (etaleInverseImage f))) u

theorem pullClass_zero {F : Ab X} {G : Ab Y} (u : (etaleInverseImage f).obj F ⟶ G)
    (s : integers X ⟶ F) :
    pullClass f u (Ext.mk₀ s) = Ext.mk₀ (pullGlobal f u s) := by
  rw [pullClass,← pre_post,Ext.mapExactFunctor_mk₀,extPost,Ext.mk₀_comp_mk₀,
    extPre,Ext.mk₀_comp_mk₀]

theorem pullClass_post {F F' : Ab X} {G G' : Ab Y}
    (u : (etaleInverseImage f).obj F ⟶ G) (v : (etaleInverseImage f).obj F' ⟶ G')
    (i : F ⟶ F') (j : G ⟶ G') (he : (etaleInverseImage f).map i ≫ v = u ≫ j)
    (s : Sheaf.H.{0} F r) :
    pullClass f v (extPost s i) = extPost (pullClass f u s) j := by
  rw [pullClass,pullClass,map_post,pre_post,post_post,post_post,he]

theorem includeQ_class (s : Sheaf.H.{0} (quotient p K k) r) :
    pullClass f (cyclesPull f hf a (k+1)) (extPost s (includeQ p K k)) =
      extPost (pullClass f (quotientPull f hf a k) s) (includeQ q L k) :=
  pullClass_post f _ _ _ _ (includeQ_pull f hf a k) s

theorem boundary_pull {S : ShortComplex (Ab X)} {T : ShortComplex (Ab Y)}
    (h : S.ShortExact) (g : T.ShortExact) (l : S.map (etaleInverseImage f) ⟶ T)
    (s : Sheaf.H.{0} S.X₃ r) :
    pullClass f l.τ₁ (s.comp h.extClass rfl) =
      (pullClass f l.τ₃ s).comp g.extClass rfl := by
  have he : (h.map_of_exact (etaleInverseImage f)).extClass.comp
      (Ext.mk₀ l.τ₁) (add_zero 1) =
      (Ext.mk₀ l.τ₃).comp g.extClass (zero_add 1) :=
    ShortComplex.ShortExact.extClass_naturality _ _ l
  unfold pullClass
  rw [← pre_post,extPost,Ext.mapExactFunctor_comp,Ext.mapExactFunctor_extClass,
    Ext.comp_assoc_of_third_deg_zero]
  have hw := congrArg (fun t : Ext.{0} ((etaleInverseImage f).obj S.X₃) T.X₁ 1 =>
    (s.mapExactFunctor (etaleInverseImage f)).comp t rfl) he
  dsimp only at hw
  rw [hw,← Ext.comp_assoc_of_second_deg_zero,← pre_post]
  exact (Ext.comp_assoc _ _ _ (zero_add r) rfl (congrArg (·+1) (zero_add r))).symm

theorem delta_natural (s : Sheaf.H.{0} (quotient p K k) r) :
    pullClass f (cyclesPull f hf a k) (delta p K k r s) =
      delta q L k r (pullClass f (quotientPull f hf a k) s) :=
  boundary_pull f (row_exact p K k) (row_exact q L k) (rowPull f hf a k) s

end Comparison

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
