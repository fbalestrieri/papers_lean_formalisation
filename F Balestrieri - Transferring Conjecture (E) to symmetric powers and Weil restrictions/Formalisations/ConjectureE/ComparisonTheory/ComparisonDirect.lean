import ConjectureE.ComparisonTheory.ComparisonSections

/-! # Pullback of discontinuous terms under base change and coefficient maps -/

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

include hf in
theorem test_square (j : D.left ⟶ U.left) (hj : j ≫ U.hom = D.hom ≫ f) :
    j ≫ U.hom ≫ p = D.hom ≫ q := by rw [← Category.assoc,hj,Category.assoc,hf]

include hf in
theorem test_base (U : X.Etale) :
    pullback.fst U.hom f ≫ U.hom ≫ p = ((etaleBaseChange f).obj U).hom ≫ q :=
  test_square (D := (etaleBaseChange f).obj U) (U := U) f hf _ pullback.condition

variable [Smooth p] [Smooth q]

def stageDirect : stage p K k ⟶ (etaleDirectImage f).obj (stage q L k) where
  hom :=
    { app := fun V => AddCommGrpCat.ofHom (stageAlong
        (pullback.fst V.unop.hom f) (test_base f hf V.unop) a k).raw
      naturality := by
        intro V W i
        apply AddCommGrpCat.ext
        intro s
        let l := pullback.fst W.unop.hom f ≫ i.unop.left
        have hl : l ≫ V.unop.hom ≫ p = ((etaleBaseChange f).obj W.unop).hom ≫ q := by
          rw [show l = _ from rfl,Category.assoc,test_over p i.unop,test_base f hf]
        refine (stageAlong_comp i.unop.left (test_over p i.unop) (pullback.fst W.unop.hom f)
          (test_base f hf W.unop) l hl rfl (AddMonoidHom.id K) a k s).trans ?_
        exact (stageAlong_comp (pullback.fst V.unop.hom f) (test_base f hf V.unop)
          ((etaleBaseChange f).map i.unop).left (test_over q ((etaleBaseChange f).map i.unop))
          l hl (etaleBaseChange_square f i.unop).w.symm a (AddMonoidHom.id L) k s).symm }

def stagePull : (etaleInverseImage f).obj (stage p K k) ⟶ stage q L k :=
  ((etaleAdj f).homEquiv _ _).symm (stageDirect f hf a k)

theorem stagePull_at (j : D.left ⟶ U.left) (hj : j ≫ U.hom = D.hom ≫ f)
    (s : Sec (stage p K k) U) :
    SheafLift.pull f (stagePull f hf a k) j hj s =
      (stageAlong j (test_square f hf j hj) a k).raw s := by
  rw [SheafLift.pull,stagePull,Equiv.apply_symm_apply]
  exact stageAlong_comp (pullback.fst U.hom f) (test_base f hf U)
    (toChanged f j hj).left (test_over q (toChanged f j hj)) j (test_square f hf j hj)
    (pullback.lift_fst ..) a (AddMonoidHom.id L) k s

theorem differential_pull :
    (etaleInverseImage f).map (differential p K k) ≫ stagePull f hf a (k+1) =
      stagePull f hf a k ≫ differential q L k := by
  apply ((etaleAdj f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left,Adjunction.homEquiv_naturality_right,
    stagePull,stagePull,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact sec_ext fun _ _ => rfl

end Comparison

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
