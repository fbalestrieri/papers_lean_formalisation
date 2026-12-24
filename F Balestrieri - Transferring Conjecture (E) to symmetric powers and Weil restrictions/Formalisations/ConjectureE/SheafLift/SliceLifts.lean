import ConjectureE.SheafLift.SliceOverlap

/-! # Cohomological vanishing detected on any étale test -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.SliceTest
open RootTrace
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 380000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {n r : ℕ}
attribute [local instance] inverse_additive inverse_left

attribute [local instance] direct_right direct_additive

variable {U V W D : X.Etale} {A : Ab X} {B : Ab U.left}
    (u : (etaleInverseImage U.hom).obj A ⟶ B)
open Restriction (lift_near step_near)

open Support
variable {u} {z : Sec (two A) U} {w : global (one B)}

theorem Correspond.lifts (h : Correspond u z w) (hu : Compatible u) : Lifts A z := by
  classical
  choose S i hi y b hy hb using h.near
  have hc : Covers i := fun t => ⟨t,hi t⟩
  let fibre (V : X.Etale) (j : V ⟶ U) := {a : Tags S V // base i a = j}
  let anchor (V : X.Etale) (j : V ⟶ U) (t : Nonempty (fibre V j)) := Classical.choice t
  have ex (V : X.Etale) (a : Tags S V) : ∃ x : Sec (mid A) V, ∀ (j : V ⟶ U)
      (e : base i a = j), let r := anchor V j ⟨a,e⟩
        atTest (step A) V x = entry y a - entry y r.val ∧
        (compare u j).zero x = image i b a e - image i b r.val r.property := by
    let j := base i a
    let r := anchor V j ⟨a,rfl⟩
    obtain ⟨x,hx⟩ := on_overlap i hu y b hy hb j a r.val rfl r.property
    refine ⟨x,?_⟩
    rintro _ rfl
    exact hx
  choose s hs using ex
  have eq (V : X.Etale) (j : V ⟶ U) (a c : Tags S V) (ha : base i a = j)
      (hc : base i c = j) :
      atTest (step A) V (s V a - s V c) = entry y a - entry y c ∧
      (compare u j).zero (s V a - s V c) = image i b a ha - image i b c hc := by
    rw [map_sub,map_sub,(hs V a j ha).1,(hs V c j hc).1,(hs V a j ha).2,
      (hs V c j hc).2,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    exact ⟨rfl,rfl⟩
  haveI := injective_underlying (mid A)
  obtain ⟨t,ht⟩ := adjust_family S (I := (mid A).obj) s
  let v := fun l => y l - atTest (step A) _ (t l)
  obtain ⟨x,hx⟩ := glue_cover i hc v (by
    intro V l m a c hac
    let r : Tags S V := ⟨l,a⟩
    let q : Tags S V := ⟨m,c⟩
    let j := base i q
    have d := eq V j r q hac rfl
    have e : res (mid A) a (t l) - res (mid A) c (t m) = s V r - s V q := by
      apply ht V r q
      intro W f
      change _ = res (mid A) f (s V r - s V q)
      have d' := eq W (f ≫ j) (pullTag f r) (pullTag f q)
        ((Category.assoc ..).trans (congrArg (f ≫ ·) hac)) (Category.assoc ..)
      apply hu.unique (f ≫ j)
      · rw [d'.1,natural,d.1,map_sub]
        unfold entry
        rw [res_comp,res_comp]
      · rw [d'.2,(square u f (show f ≫ j = f ≫ j from rfl)).zero,d.2,map_sub,
          image_res,image_res]
    have he := d.1
    rw [← e,map_sub] at he
    unfold v
    rw [map_sub,map_sub,← natural,← natural]
    change entry y r - _ = entry y q - _
    linear_combination (norm := abel) -he)
  refine ⟨x,eq_cover i hc fun l => ?_⟩
  rw [← natural,hx]
  unfold v
  rw [map_sub,last_zero,sub_zero,hy]

end
end ConjectureE.SheafLift.SliceTest
