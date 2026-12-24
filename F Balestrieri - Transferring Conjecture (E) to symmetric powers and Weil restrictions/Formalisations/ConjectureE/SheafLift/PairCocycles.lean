import ConjectureE.SheafLift.ChartExtension

/-! # Solving one-cocycles on the intersections of an étale cover -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X : Scheme.{0}} {A : Ab X} {U T W V : X.Etale}

namespace Edges

abbrev side (l : U ⟶ T) (x y : V ⟶ U) (h : x ≫ l = y ≫ l) :=
  pullback.lift x y h

theorem side_comp (l : U ⟶ T) (x y : V ⟶ U) (h : x ≫ l = y ≫ l) (f : W ⟶ V) :
    f ≫ side l x y h = side l (f ≫ x) (f ≫ y) (by rw [Category.assoc,h,Category.assoc]) := by
  apply pullback.hom_ext <;> simp only [side,pullback.lift_fst,pullback.lift_snd,Category.assoc]

theorem solve [Injective A] (l : U ⟶ T) (d : Sec A (pullback l l))
    (h : ∀ ⦃V : X.Etale⦄ (x y z : V ⟶ U) (e : x ≫ l = y ≫ l) (t : y ≫ l = z ≫ l),
      res A (side l x y e) d + res A (side l y z t) d = res A (side l x z (e.trans t)) d) :
    ∃ b : Sec A U, res A (pullback.fst l l) b - res A (pullback.snd l l) b = d := by
  classical
  let S {V : X.Etale} (x : V ⟶ U) := {y : V ⟶ U | x ≫ l = y ≫ l}
  have ne {V : X.Etale} (x : V ⟶ U) : (S x).Nonempty := ⟨x,rfl⟩
  let base {V : X.Etale} (x : V ⟶ U) := (ne x).choose
  have hb {V : X.Etale} (x : V ⟶ U) : x ≫ l = base x ≫ l := (ne x).choose_spec
  let a (V : X.Etale) (x : V ⟶ U) := res A (side l x (base x) (hb x)) d
  have eq {V : X.Etale} (x y : V ⟶ U) (e : x ≫ l = y ≫ l) :
      a V x - a V y = res A (side l x y e) d := by
    have ee : S x = S y := by unfold S; rw [e]
    have eb : base x = base y :=
      congrArg (fun s : {s : Set (V ⟶ U) // s.Nonempty} => s.property.choose)
        (show (⟨_,ne x⟩ : {s : Set (V ⟶ U) // s.Nonempty}) = ⟨_,ne y⟩ from Subtype.ext ee)
    have hside : side l x (base x) (hb x) = side l x (base y) (e.trans (hb y)) := by
      apply pullback.hom_ext <;> simp only [side,pullback.lift_fst,pullback.lift_snd,eb]
    dsimp only [a]
    rw [hside]
    exact sub_eq_iff_eq_add.mpr (h x y _ e (hb y)).symm
  haveI := injective_underlying A
  obtain ⟨b,hb'⟩ := adjust (I := A.obj) U a
  refine ⟨b,?_⟩
  let x := pullback.fst l l
  let y := pullback.snd l l
  have e : x ≫ l = y ≫ l := pullback.condition
  have hid : side l x y e = 𝟙 _ := by
    apply pullback.hom_ext <;> simp only [side,pullback.lift_fst,pullback.lift_snd,Category.id_comp,x,y]
  have H := hb' _ x y (by
    intro V f
    change _ = res A f _
    rw [eq x y e,res_comp,side_comp]
    exact eq _ _ _)
  rw [eq x y e,hid,res_id] at H
  exact H

variable {l : U ⟶ T} {a b : W ⟶ U} (e : a ≫ l = b ≫ l)

def Cocycle (a b : W ⟶ U) (d : Sec A W) : Prop :=
  ∀ ⦃R : X.Etale⦄ (f g k : R ⟶ W), f ≫ b = g ≫ a → f ≫ a = k ≫ a → g ≫ b = k ≫ b →
    res A f d + res A g d = res A k d

theorem local_side [Surjective (side l a b e).left]
    (x y : V ⟶ U) (h : x ≫ l = y ≫ l) :
    ∃ (R : X.Etale) (i : R ⟶ V) (_ : Surjective i.left) (f : R ⟶ W),
      f ≫ a = i ≫ x ∧ f ≫ b = i ≫ y := by
  let s := side l a b e
  let t := side l x y h
  have H := pullback.condition (f := s) (g := t)
  refine ⟨_,_,MorphismProperty.of_isPullback (P := @Surjective)
    (left_square s t) (inferInstanceAs (Surjective (side l a b e).left)),pullback.fst s t,?_,?_⟩
  · simpa only [s,t,side,Category.assoc,pullback.lift_fst] using
      congrArg (· ≫ pullback.fst l l) H
  · simpa only [s,t,side,Category.assoc,pullback.lift_snd] using
      congrArg (· ≫ pullback.snd l l) H

theorem descend_side [Surjective (side l a b e).left] {d : Sec A W} (hd : Cocycle a b d) :
    ∃ t, res A (side l a b e) t = d := by
  apply descend (side l a b e) d
  intro V f g h
  have h₁ : f ≫ a = g ≫ a := by
    simpa only [side,Category.assoc,pullback.lift_fst] using congrArg (· ≫ pullback.fst l l) h
  have h₂ : f ≫ b = g ≫ b := by
    simpa only [side,Category.assoc,pullback.lift_snd] using congrArg (· ≫ pullback.snd l l) h
  obtain ⟨R,i,hi,k,hk,hk'⟩ := local_side e (f ≫ b) (f ≫ b) rfl
  apply res_injective _ i
  rw [res_comp,res_comp]
  have z := hd (i ≫ f) k (i ≫ f) (by rw [Category.assoc,hk]) rfl (by rw [hk',Category.assoc])
  have z' := hd (i ≫ f) k (i ≫ g) (by rw [Category.assoc,hk])
    (by rw [Category.assoc,Category.assoc,h₁]) (by rw [hk',Category.assoc,h₂])
  exact z.symm.trans z'

theorem pull_of_side {T' : X.Etale} (d : Sec A (pullback l l)) {x y : V ⟶ U} (h : x ≫ l = y ≫ l)
    (i : T' ⟶ V) (f : T' ⟶ W) (hf : f ≫ a = i ≫ x) (hg : f ≫ b = i ≫ y) :
    res A i (res A (side l x y h) d) = res A f (res A (side l a b e) d) := by
  rw [res_comp,res_comp]
  apply congrArg (fun m => res A m d)
  apply pullback.hom_ext <;> simp only [side,Category.assoc,pullback.lift_fst,pullback.lift_snd,hf,hg]

theorem solve_cover [Injective A] [Surjective (side l a b e).left] (d : Sec A W) (hd : Cocycle a b d) :
    ∃ t : Sec A U, res A a t - res A b t = d := by
  obtain ⟨q,hq⟩ := descend_side e hd
  have H : ∀ ⦃V : X.Etale⦄ (x y z : V ⟶ U) (u : x ≫ l = y ≫ l) (v : y ≫ l = z ≫ l),
      res A (side l x y u) q + res A (side l y z v) q = res A (side l x z (u.trans v)) q := by
    intro V x y z u v
    obtain ⟨R,i,hi,f,hf,hf'⟩ := local_side e x y u
    apply res_injective _ i
    rw [map_add,pull_of_side e q u i f hf hf',hq,res_comp,res_comp,side_comp,side_comp]
    obtain ⟨S,j,hj,g,hg,hg'⟩ := local_side e (i ≫ y) (i ≫ z) (by rw [Category.assoc,v,Category.assoc])
    apply res_injective _ j
    rw [map_add,pull_of_side e q _ j g hg hg',hq,res_comp,res_comp,side_comp]
    obtain ⟨D,r,hr,k,hk,hk'⟩ := local_side e (j ≫ i ≫ x) (j ≫ i ≫ z)
      (by simp only [Category.assoc,u,v])
    apply res_injective _ r
    rw [map_add,pull_of_side e q _ r k hk hk',hq,res_comp,res_comp]
    exact hd _ _ _ (by simp only [Category.assoc,hf',hg]) (by simp only [Category.assoc,hf,hk])
      (by simp only [Category.assoc,hg',hk'])
  obtain ⟨t,ht⟩ := solve l q H
  refine ⟨t,?_⟩
  rw [← hq,← ht,map_sub,res_comp,res_comp]
  simp only [side,pullback.lift_fst,pullback.lift_snd]

end Edges

end
end ConjectureE.SheafLift
