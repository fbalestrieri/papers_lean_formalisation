import ConjectureE.SheafLift.RestrictionTests

/-! # Lifting a primitive over an open subscheme with prescribed image -/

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

def Compatible : Prop := ∀ (T : X.Etale) (h : Nonempty (T ⟶ U)),
  Function.Bijective (compare u h).coeff

variable {u}

theorem Compatible.unique (hu : Compatible u) (ht : Nonempty (T ⟶ U))
    {x y : Sec (mid A) T}
    (h : atTest (step A) T x = atTest (step A) T y)
    (e : (compare u ht).zero x = (compare u ht).zero y) : x = y := by
  obtain ⟨b,hb⟩ := step_exact A (x-y) (by rw [map_sub,h,sub_self])
  have he : b = 0 := by
    apply (hu T ht).injective
    apply atTest_injective (Injective.ι B) _
    rw [← (compare u ht).inc,hb,map_sub,e,sub_self,map_zero,map_zero]
  rwa [he,map_zero,eq_comm,sub_eq_zero] at hb

theorem Compatible.adjust (hu : Compatible u) (ht : Nonempty (T ⟶ U))
    (y : Sec (one A) T) (v : Sec (mid B) (localTest ht))
    (e : (compare u ht).first y = atTest (step B) _ v)
    (x : Sec (mid A) T) (hx : atTest (step A) T x = y) :
    ∃ z : Sec (mid A) T, atTest (step A) T z = y ∧ (compare u ht).zero z = v := by
  obtain ⟨b,hb⟩ := step_exact B (v - (compare u ht).zero x)
    (by rw [map_sub,← (compare u ht).step_comm,hx,e,sub_self])
  obtain ⟨c,rfl⟩ := (hu T ht).surjective b
  refine ⟨atTest (Injective.ι A) T c + x,by rw [map_add,step_zero,zero_add,hx],?_⟩
  rw [map_add,(compare u ht).inc,hb,sub_add_cancel]

variable [Mono U.hom]

theorem Compatible.lift (hu : Compatible u) (ht : Nonempty (T ⟶ U))
    (y : Sec (one A) T) (v : Sec (mid B) (localTest ht))
    (hy : atTest (last A) T y = 0)
    (e : (compare u ht).first y = atTest (step B) _ v) :
    ∃ z : Sec (mid A) T, atTest (step A) T z = y ∧ (compare u ht).zero z = v := by
  choose S i hi a ha using step_near hy
  let hs (t) : Nonempty (S t ⟶ U) := ⟨i t ≫ Classical.choice ht⟩
  have hc : Covers i := fun t => ⟨t,hi t⟩
  choose x hx hv using fun t => hu.adjust (hs t) (res (one A) (i t) y)
    (res (mid B) (along (hs t) ht (i t)) v)
    (by rw [(square u _ ht _).first,e,natural]) (a t) (ha t)
  obtain ⟨z,hz⟩ := glue_cover i hc x (by
    intro W s t f g h
    have hw : Nonempty (W ⟶ U) := ⟨f ≫ Classical.choice (hs s)⟩
    apply hu.unique hw
    · rw [natural,natural,hx,hx,res_comp,res_comp,h]
    · rw [(square u hw (hs s) f).zero,(square u hw (hs t) g).zero,hv,hv,
        res_comp,res_comp,along_comp,along_comp,h])
  refine ⟨z,eq_cover i hc (fun t => ?_),eq_cover _ (covers_along ht hs i hc) fun t => ?_⟩
  · rw [← natural,hz,hx]
  · rw [← (square u _ _ _).zero,hz,hv]

end
end ConjectureE.SheafLift.Restriction
