import ConjectureE.SheafLift.RestrictionPrimitives

/-! # Local lifts with prescribed primitives on an open subscheme -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Restriction
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X : Scheme.{0}} {U T V W : X.Etale}
    {A : Ab X} {B : Ab U.left} (u : (etaleInverseImage U.hom).obj A ⟶ B)

variable [Mono U.hom]
    (z : Sec (two A) U) (w : global (one B))

def Correspond : Prop := ∀ (T : X.Etale) (j : T ⟶ U),
  (compare u (show Nonempty (T ⟶ U) from ⟨j⟩)).second (res _ j z) =
    atTest (last B) _ (onTest w _)

variable {u z w}

theorem Correspond.near (h : Correspond u z w) (t : U.left) :
    ∃ (V : X.Etale) (i : V ⟶ U), t ∈ Set.range i.left ∧
      ∃ (y : Sec (one A) V) (b : Sec (mid B) (localTest (show Nonempty (V ⟶ U) from ⟨i⟩))),
        atTest (last A) V y = res _ i z ∧
        (compare u ⟨i⟩).first y - onTest w _ = atTest (step B) _ b := by
  obtain ⟨T,j,⟨s,rfl⟩,y,hy⟩ := lift_near (last A) z t
  have ht : Nonempty (T ⟶ U) := ⟨j⟩
  let d := (compare u ht).first y - onTest w _
  have hd : atTest (last B) _ d = 0 := by
    unfold d
    rw [map_sub,← (compare u ht).last_comm,hy,h T j,sub_self]
  obtain ⟨S,b,hs,x,hx⟩ := step_near hd s
  obtain ⟨V,a,hv,l,hl,e⟩ := refine_local ht b
  obtain ⟨s',hs'⟩ := e hs
  refine ⟨V,a ≫ j,⟨s',congrArg j.left hs'⟩,res _ a y,res _ l x,?_,?_⟩
  · rw [natural,hy,res_comp]
  · rw [natural,hx,res_comp,hl]
    unfold d
    rw [map_sub,onTest_res,(square u hv ht a).first]

variable {ι : Type} {S : ι → X.Etale} (i : ∀ t, S t ⟶ U)

abbrev hasTag (a : Tags S T) : Nonempty (T ⟶ U) := ⟨a.2 ≫ i a.1⟩

abbrev image (b : ∀ t, Sec (mid B) (localTest (show Nonempty (S t ⟶ U) from ⟨i t⟩)))
    (a : Tags S T) :=
  res (mid B) (along (hasTag i a) ⟨i a.1⟩ a.2) (b a.1)

theorem image_res (b : ∀ t, Sec (mid B) (localTest (show Nonempty (S t ⟶ U) from ⟨i t⟩)))
    (a : Tags S T) (l : V ⟶ T) :
    res (mid B) (along (hasTag i (pullTag l a)) (hasTag i a) l) (image i b a) =
      image i b (pullTag l a) := by
  unfold image
  rw [res_comp,along_comp]

abbrev entry (y : ∀ t, Sec (one A) (S t)) (a : Tags S T) :=
  res (one A) a.2 (y a.1)

theorem on_overlap (hu : Compatible u) (y : ∀ t, Sec (one A) (S t))
    (b : ∀ t, Sec (mid B) (localTest (show Nonempty (S t ⟶ U) from ⟨i t⟩)))
    (hy : ∀ t, atTest (last A) _ (y t) = res _ (i t) z)
    (hb : ∀ t, (compare u ⟨i t⟩).first (y t) - onTest w _ = atTest (step B) _ (b t))
    (a c : Tags S T) :
    ∃ x : Sec (mid A) T, atTest (step A) T x = entry y a - entry y c ∧
      (compare u (hasTag i a)).zero x = image i b a - image i b c := by
  apply hu.lift
  · have e : a.2 ≫ i a.1 = c.2 ≫ i c.1 := by
      apply MorphismProperty.Over.Hom.ext
      apply (cancel_mono U.hom).mp
      rw [MorphismProperty.Over.w,MorphismProperty.Over.w]
    unfold entry
    rw [map_sub,natural,natural,hy,hy,res_comp,res_comp,e,sub_self]
  · have he (f : Tags S T) : (compare u (hasTag i f)).first (entry y f) - onTest w _ =
        atTest (step B) _ (image i b f) := by
      unfold entry image
      rw [natural,← hb,map_sub,onTest_res,(square u _ _ _).first]
    rw [map_sub,map_sub,← he a,← he c,sub_sub_sub_cancel_right]

end
end ConjectureE.SheafLift.Restriction
