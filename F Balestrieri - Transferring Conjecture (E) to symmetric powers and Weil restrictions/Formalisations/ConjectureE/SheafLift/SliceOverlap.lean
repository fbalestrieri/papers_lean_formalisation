import ConjectureE.SheafLift.SlicePrimitives

/-! # Local lifts on tests mapping to the same étale object -/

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

variable (z : Sec (two A) U) (w : global (one B))

def Correspond : Prop := ∀ (T : X.Etale) (j : T ⟶ U),
  (compare u j).second (res _ j z) = atTest (last B) _ (onTest w _)

variable {u z w}

theorem Correspond.near (h : Correspond u z w) (t : U.left) :
    ∃ (V : X.Etale) (i : V ⟶ U), t ∈ Set.range i.left ∧
      ∃ (y : Sec (one A) V) (b : Sec (mid B) (localTest i)),
        atTest (last A) V y = res _ i z ∧
        (compare u i).first y - onTest w _ = atTest (step B) _ b := by
  obtain ⟨T,j,⟨s,rfl⟩,y,hy⟩ := lift_near (last A) z t
  let d := (compare u j).first y - onTest w _
  have hd : atTest (last B) _ d = 0 := by
    unfold d
    rw [map_sub,← (compare u j).last_comm,hy,h T j,sub_self]
  obtain ⟨S,b,hs,x,hx⟩ := step_near hd s
  obtain ⟨V,a,l,hl,e⟩ := refine_local j b
  obtain ⟨s',hs'⟩ := e hs
  refine ⟨V,a ≫ j,⟨s',congrArg j.left hs'⟩,res _ a y,res _ l x,?_,?_⟩
  · rw [natural,hy,res_comp]
  · rw [natural,hx,res_comp,hl]
    unfold d
    rw [map_sub,onTest_res,(square u a (show a ≫ j = a ≫ j from rfl)).first]

variable {ι : Type} {S : ι → X.Etale} (i : ∀ t, S t ⟶ U)

abbrev base (a : Tags S V) := a.2 ≫ i a.1
abbrev entry (y : ∀ t, Sec (one A) (S t)) (a : Tags S V) := res (one A) a.2 (y a.1)

abbrev image (b : ∀ t, Sec (mid B) (localTest (i t))) (a : Tags S V)
    {j : V ⟶ U} (e : base i a = j) :=
  res (mid B) (along a.2 e) (b a.1)

theorem image_res (b : ∀ t, Sec (mid B) (localTest (i t))) (a : Tags S V)
    {j : V ⟶ U} (e : base i a = j) (l : W ⟶ V) :
    res (mid B) (along l (show l ≫ j = l ≫ j from rfl)) (image i b a e) =
      image i b (pullTag l a) (show base i (pullTag l a) = l ≫ j by
        rw [← e]; exact Category.assoc ..) := by
  unfold image
  rw [res_comp]
  rfl

theorem on_overlap (hu : Compatible u) (y : ∀ t, Sec (one A) (S t))
    (b : ∀ t, Sec (mid B) (localTest (i t)))
    (hy : ∀ t, atTest (last A) _ (y t) = res _ (i t) z)
    (hb : ∀ t, (compare u (i t)).first (y t) - onTest w _ = atTest (step B) _ (b t))
    (j : V ⟶ U) (a c : Tags S V) (ha : base i a = j) (hc : base i c = j) :
    ∃ x : Sec (mid A) V, atTest (step A) V x = entry y a - entry y c ∧
      (compare u j).zero x = image i b a ha - image i b c hc := by
  apply hu.lift
  · unfold entry
    rw [map_sub,natural,natural,hy,hy,res_comp,res_comp,show a.2 ≫ i a.1 = c.2 ≫ i c.1
      from ha.trans hc.symm,sub_self]
  · have he (f : Tags S V) (hf : base i f = j) : (compare u j).first (entry y f) - onTest w _ =
        atTest (step B) _ (image i b f hf) := by
      unfold entry image
      rw [natural,← hb,map_sub,onTest_res,(square u f.2 hf).first]
    rw [map_sub,map_sub,← he a ha,← he c hc,sub_sub_sub_cancel_right]

end
end ConjectureE.SheafLift.SliceTest
