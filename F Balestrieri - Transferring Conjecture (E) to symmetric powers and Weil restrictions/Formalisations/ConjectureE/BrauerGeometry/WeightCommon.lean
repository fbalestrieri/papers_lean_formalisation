import ConjectureE.BrauerGeometry.WeightPair

/-! # Local common refinements with frames in the pullback -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.Gabber.Twist.Weight
open SheafLift SheafLift.RootTrace Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 540000
set_option maxRecDepth 3500

variable {X Y Z : Scheme.{0}} {n : ℕ}
attribute [local instance] inverse_additive inverse_left
attribute [local instance] direct_right direct_additive

variable {f : Y ⟶ X} {z : Representative X n}

variable {C D E F : Chart f z} {T V W : Y.Etale}
namespace Refine

theorem compare (i : T ⟶ C.U.test) (j : T ⟶ D.U.test) (x : T.left) :
    ∃ (E : Chart f z) (v : E.U.test ⟶ T) (g : Map C E) (h : Map D E) (w : space E.U.R),
      v.left w = x ∧ g.base.site = v ≫ i ∧ h.base.site = v ≫ j := by
  let a := i.left ≫ spec C.r
  let b := j.left ≫ spec D.r
  have ha : a ≫ C.a.P.map = T.hom ≫ f := by
    unfold a
    rw [Category.assoc,C.comm,← Category.assoc]
    exact congrArg (· ≫ f) (MorphismProperty.Over.w i)
  have hb : b ≫ D.a.P.map = T.hom ≫ f := by
    unfold b
    rw [Category.assoc,D.comm,← Category.assoc]
    exact congrArg (· ≫ f) (MorphismProperty.Over.w j)
  let m := pullback.lift a b (ha.trans hb.symm)
  let u := pullback.fst C.a.P.map D.a.P.map
  let t := pullback.snd C.a.P.map D.a.P.map
  obtain ⟨c,s,hs,g,h,hp,hu,ht,hx⟩ :=
    lift_pair C.a D.a (u ≫ C.a.P.map) u t rfl pullback.condition.symm (m x)
  obtain ⟨P,v,r,w,hw,hr,hv⟩ := above (T := T) (u ≫ C.a.P.map) m
    (by rw [← Category.assoc,pullback.lift_fst];exact ha) c s hp x hx
  let E : Chart f z := ⟨P,c,r,hr⟩
  have hg : (v ≫ i).left ≫ spec C.r = spec E.r ≫ spec g.hom := by
    change (v.left ≫ i.left) ≫ spec C.r = spec r ≫ _
    rw [← hu,← Category.assoc,hv,Category.assoc v.left m,pullback.lift_fst,Category.assoc]
  have hh : (v ≫ j).left ≫ spec D.r = spec E.r ≫ spec h.hom := by
    change (v.left ≫ j.left) ≫ spec D.r = spec r ≫ _
    rw [← ht,← Category.assoc,hv,Category.assoc v.left m,pullback.lift_snd,Category.assoc]
  obtain ⟨g',hg',_⟩ := map_of_square (C := C) (D := E) _ g hg
  obtain ⟨h',hh',_⟩ := map_of_square (C := D) (D := E) _ h hh
  exact ⟨E,v,g',h',w,hw,hg',hh'⟩

theorem tagged (L : Trivialization f z) (i : T ⟶ C.U.test) (j : T ⟶ D.U.test) (x : T.left) :
    ∃ (E : Chart f z) (_ : L.Tag E) (v : E.U.test ⟶ T)
      (g : Map C E) (h : Map D E) (w : space E.U.R),
      v.left w = x ∧ g.base.site = v ≫ i ∧ h.base.site = v ≫ j := by
  obtain ⟨E,v,g,h,w,hw,hg,hh⟩ := compare i j x
  obtain ⟨F,u,t,ht,⟨s⟩⟩ := L.cover E w
  exact ⟨F,s,u.base.site ≫ v,g.comp u,h.comp u,t,(congrArg v.left ht).trans hw,
    (g.base.site_comp u.base).trans (by rw [hg,Category.assoc]),
    (h.base.site_comp u.base).trans (by rw [hh,Category.assoc])⟩

end Refine

end
end ConjectureE.Gabber.Twist.Weight
