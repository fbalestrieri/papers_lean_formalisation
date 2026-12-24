import ConjectureE.SheafLift.EtaleSlice

/-! # Lifting primitives over an étale slice -/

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

variable {u}
theorem Compatible.unique (hu : Compatible u) (ht : V ⟶ U)
    {x y : Sec (mid A) V}
    (h : atTest (step A) V x = atTest (step A) V y)
    (e : (compare u ht).zero x = (compare u ht).zero y) : x = y := by
  obtain ⟨b,hb⟩ := step_exact A (x-y) (by rw [map_sub,h,sub_self])
  have he : b = 0 := by
    apply (hu V ht).injective
    apply atTest_injective (Injective.ι B) _
    rw [← (compare u ht).inc,hb,map_sub,e,sub_self,map_zero,map_zero]
  rwa [he,map_zero,eq_comm,sub_eq_zero] at hb

theorem Compatible.adjust (hu : Compatible u) (ht : V ⟶ U)
    (y : Sec (one A) V) (v : Sec (mid B) (localTest ht))
    (e : (compare u ht).first y = atTest (step B) _ v)
    (x : Sec (mid A) V) (hx : atTest (step A) V x = y) :
    ∃ z : Sec (mid A) V, atTest (step A) V z = y ∧ (compare u ht).zero z = v := by
  obtain ⟨b,hb⟩ := step_exact B (v - (compare u ht).zero x)
    (by rw [map_sub,← (compare u ht).step_comm,hx,e,sub_self])
  obtain ⟨c,rfl⟩ := (hu V ht).surjective b
  refine ⟨atTest (Injective.ι A) V c + x,by rw [map_add,step_zero,zero_add,hx],?_⟩
  rw [map_add,(compare u ht).inc,hb,sub_add_cancel]

theorem Compatible.lift (hu : Compatible u) (j : V ⟶ U)
    (y : Sec (one A) V) (v : Sec (mid B) (localTest j))
    (hy : atTest (last A) V y = 0)
    (e : (compare u j).first y = atTest (step B) _ v) :
    ∃ z : Sec (mid A) V, atTest (step A) V z = y ∧ (compare u j).zero z = v := by
  choose S i hi a ha using step_near hy
  let l t := along (i t) (show i t ≫ j = i t ≫ j from rfl)
  have hc : Covers i := fun t => ⟨t,hi t⟩
  have hc' : Covers l := fun t => ⟨t,hi t⟩
  choose x hx hv using fun t => hu.adjust (i t ≫ j) (res (one A) (i t) y)
    (res (mid B) (l t) v)
    (by rw [(square u (i t) (show i t ≫ j = i t ≫ j from rfl)).first,e,natural]) (a t) (ha t)
  obtain ⟨z,hz⟩ := glue_cover i hc x (by
    intro W s t f g h
    let r := (f ≫ i s) ≫ j
    have h₁ : f ≫ i s ≫ j = r := (Category.assoc ..).symm
    have h₂ : g ≫ i t ≫ j = r := by rw [← Category.assoc,← h]
    apply hu.unique r
    · rw [natural,natural,hx,hx,res_comp,res_comp,h]
    · rw [(square u f h₁).zero,(square u g h₂).zero,hv,hv,res_comp,res_comp]
      exact congrArg (fun m => res (mid B) m v)
        (MorphismProperty.Over.Hom.ext (congrArg (fun a => a.left) h)))
  refine ⟨z,eq_cover i hc (fun t => ?_),eq_cover l hc' fun t => ?_⟩
  · rw [← natural,hz,hx]
  · have ee := (square u (i t) (show i t ≫ j = i t ≫ j from rfl)).zero z
    exact ee.symm.trans ((congrArg (compare u (i t ≫ j)).zero (hz t)).trans (hv t))

end
end ConjectureE.SheafLift.SliceTest
