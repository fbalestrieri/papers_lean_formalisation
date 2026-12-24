import ConjectureE.ComparisonTheory.TransferVanishing

/-! # A simultaneous étale refinement at finitely many images of a point -/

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

namespace Transfer

variable {X Y S T : Scheme.{0}} {p : X ⟶ Spec CField} {q : Y ⟶ Spec CField}
    {U V W : X.Etale} {n m k r : ℕ}

open Godement Godement.System ConjectureE.ComparisonTheory
open Lefschetz.Analytic

theorem refine_sheets {W : Scheme.{0}} {ι : Type} (w : W ⟶ Y) [Etale w]
    (x : T) (g : ι → (T ⟶ Y)) (F : Finset ι) (h : ∀ i ∈ F, g i x ∈ Set.range w) :
    ∃ (A : Scheme.{0}) (r : A ⟶ T) (_ : Etale r) (_ : IsAffine A), x ∈ Set.range r ∧
      ∀ i ∈ F, ∃ u : A ⟶ W, r ≫ g i = u ≫ w := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨A,r,_,a,ha⟩ := T.exists_Spec_apply_eq x
    exact ⟨_,r,inferInstance,inferInstance,⟨a,ha⟩,fun i hi => (Finset.notMem_empty i hi).elim⟩
  | @insert i F hi ih =>
    obtain ⟨A,r,_,_,⟨a,ha⟩,hr⟩ := ih (fun l hl => h _ (Finset.mem_insert_of_mem hl))
    obtain ⟨z,hz⟩ := h i (Finset.mem_insert_self _ _)
    have he : (r ≫ g i) a = w z := by rw [Scheme.Hom.comp_apply,ha,hz]
    obtain ⟨b,hb,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := r ≫ g i) (g := w) a z he
    obtain ⟨B,j,_,v,hv⟩ := (pullback (r ≫ g i) w).exists_Spec_apply_eq b
    let l := j ≫ pullback.fst (r ≫ g i) w
    refine ⟨Spec B,l ≫ r,inferInstance,inferInstance,⟨v,?_⟩,?_⟩
    · change r (pullback.fst (r ≫ g i) w (j v)) = x
      rw [hv,hb,ha]
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · refine ⟨j ≫ pullback.snd (r ≫ g k) w,?_⟩
        rw [Category.assoc,show l = _ from rfl,Category.assoc,pullback.condition,Category.assoc]
      · obtain ⟨u,hu⟩ := hr k hk
        exact ⟨l ≫ u,(Category.assoc l r _).trans ((congrArg (l ≫ ·) hu).trans (Category.assoc l u w).symm)⟩

end Transfer

end Jet.Analytification
end
end ConjectureE.GeometricCohomology
