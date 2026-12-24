import ConjectureE.ComparisonTheory.ComparisonPullCycles
import ConjectureE.ComparisonTheory.ComparisonKummer

/-! # Naturality of the label map on the complex étale site -/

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

include p in
theorem label_ext {A : Ab X} {u v : μ X n ⟶ A}
    (h : ∀ (U : X.Etale) (g : ZMod n),
      atTest u U (labels p (primitive n) U g) =
        atTest v U (labels p (primitive n) U g)) : u = v := by
  apply sec_ext
  intro U s
  apply eq_locally
  intro x
  obtain ⟨V,i,_,_,w,hw⟩ := Kummer.integral_test p U x
  obtain ⟨g,hg⟩ := labels_surjective p (primitive n) V (res _ i s)
  refine ⟨V,i,w,hw,?_⟩
  rw [← natural,← natural,← hg]
  exact h _ _

omit [Smooth p] in
theorem direct_label (U : X.Etale) (g : ZMod n) :
    atTest ((etaleAdj f).homEquiv _ _ (inverseImageRoots f n)) U
        (labels p (primitive n) U g) =
      labels (f ≫ p) (primitive n) ((etaleBaseChange f).obj U) g := by
  let V := (etaleBaseChange f).obj U
  let i : V.left ⟶ U.left := pullback.fst U.hom f
  have hi : i ≫ U.hom = V.hom ≫ f := pullback.condition
  have e : toChanged f i hi = 𝟙 V := by
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext
    · exact (pullback.lift_fst ..).trans (Category.id_comp _).symm
    · exact MorphismProperty.Over.w _
  have H := labels_pull (U := U) (W := V) p (primitive n) f i hi g
  rw [SheafLift.pull,AddMonoidHom.comp_apply,e,res_id] at H
  exact H

theorem rootMove (b : μ X n ⟶ μ X m) (φ : ZMod n →+ ZMod m)
    (h : ∀ (U : X.Etale) (g : ZMod n),
      atTest b U (labels p (primitive n) U g) = labels p (primitive m) U (φ g)) :
    (etaleInverseImage f).map (rootsToZero p n) ≫ cyclesPull f hf φ 0 =
      ((etaleInverseImage f).map b ≫ inverseImageRoots f m) ≫ rootsToZero q m := by
  apply (cancel_mono (embed q (ZMod m) 0)).mp
  rw [Category.assoc,cyclesPull_embed,← Functor.map_comp_assoc,Category.assoc,Category.assoc]
  apply ((etaleAdj f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left,Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right,stagePull,Equiv.apply_symm_apply]
  apply label_ext (p := p)
  intro U g
  let V := (etaleBaseChange f).obj U
  change atTest (stageDirect f hf φ 0) U (atTest (embed p (ZMod n) 0) U
      (atTest (rootsToZero p n) U (labels p (primitive n) U g))) =
    atTest (embed q (ZMod m) 0) V (atTest (rootsToZero q m) V
      (atTest ((etaleAdj f).homEquiv _ _ (inverseImageRoots f m)) U
        (atTest b U (labels p (primitive n) U g))))
  rw [h,direct_label,hf]
  funext x
  change φ (zeroValue p n (atTest (rootsToZero p n) U (labels p (primitive n) U g))
    (overMap _ (test_base f hf U) x)) =
    zeroValue q m (atTest (rootsToZero q m) V (labels q (primitive m) V (φ g))) x
  rw [rootsToZero_apply,rootsToZero_apply,rootValue_label,rootValue_label]

end Comparison

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
