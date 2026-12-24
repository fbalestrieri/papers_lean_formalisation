import ConjectureE.SheafLift.RootMaps

/-! # Composition of restrictions on degree-two representatives -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry.KummerSequence
namespace ConjectureE.SheafLift
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

variable {X Y Z' : Scheme.{0}} {A : Ab X} {B : Ab Y} {C : Ab Z'}
    {T U : X.Etale} {V W : Y.Etale} {S R : Z'.Etale}

theorem ChainMap.Square.comp {f : ChainMap A T B V} {g : ChainMap A U B W}
    {f' : ChainMap B V C S} {g' : ChainMap B W C R}
    {a : T ⟶ U} {b : V ⟶ W} {c : S ⟶ R} (h : f.Square g a b) (k : f'.Square g' b c) :
    (f'.comp f).Square (g'.comp g) a c where
  coeff x := by simp only [ChainMap.comp,AddMonoidHom.comp_apply,h.coeff,k.coeff]
  zero x := by simp only [ChainMap.comp,AddMonoidHom.comp_apply,h.zero,k.zero]
  first x := by simp only [ChainMap.comp,AddMonoidHom.comp_apply,h.first,k.first]
  second x := by simp only [ChainMap.comp,AddMonoidHom.comp_apply,h.second,k.second]

variable (n : ℕ) (p : Y ⟶ X) (q : Z' ⟶ Y)

abbrev projTest (T : X.Etale) : (changed p T).left ⟶ T.left :=
  pullback.fst T.hom p

theorem projTest_w (T : X.Etale) :
    projTest p T ≫ T.hom = (changed p T).hom ≫ p := pullback.condition

abbrev between (T : X.Etale) : (changed (q ≫ p) T).left ⟶ (changed p T).left :=
  pullback.lift (projTest (q ≫ p) T) ((changed (q ≫ p) T).hom ≫ q)
    ((projTest_w (q ≫ p) T).trans (Category.assoc _ _ _).symm)

theorem between_w (T : X.Etale) :
    between p q T ≫ (changed p T).hom = (changed (q ≫ p) T).hom ≫ q := pullback.lift_snd ..

theorem between_proj (T : X.Etale) :
    between p q T ≫ projTest p T = projTest (q ≫ p) T := pullback.lift_fst ..

theorem between_nat (a : T ⟶ U) :
    between p q T ≫ (changeMap p a).left = (changeMap (q ≫ p) a).left ≫ between p q U := by
  apply pullback.hom_ext
  · change _ ≫ projTest p U = _ ≫ projTest p U
    rw [Category.assoc,Category.assoc,between_proj,← (etaleBaseChange_square p a).w,
      ← Category.assoc,between_proj]
    exact (etaleBaseChange_square (q ≫ p) a).w
  · change _ ≫ (changed p U).hom = _ ≫ (changed p U).hom
    rw [Category.assoc,Category.assoc,MorphismProperty.Over.w,between_w,between_w,
      ← Category.assoc,MorphismProperty.Over.w]

abbrev usual (T : X.Etale) := rootsMap n p (projTest p T) (projTest_w p T)

abbrev inTwoSteps (T : X.Etale) :=
  (rootsMap n q (between p q T) (between_w p q T)).comp (usual n p T)

theorem usual_square (a : T ⟶ U) :
    (usual n p T).Square (usual n p U) a (changeMap p a) :=
  rootsSquare n p _ _ _ _ a _ (etaleBaseChange_square p a).w

theorem compare_two_steps (x : Sec (two (rootsOfUnity X n)) T) :
    Lifts (rootsOfUnity Z' n)
      ((inTwoSteps n p q T).second x - (usual n (q ≫ p) T).second x) := by
  refine compare_natural (q ≫ p) _ _ (fun a =>
    (usual_square n p a).comp (rootsSquare n q _ _ _ _ _ _ (between_nat p q a)))
    (fun a => usual_square n (q ≫ p) a) ?_ T x
  intro V z
  have he : (between p q V ≫ projTest p V) ≫ V.hom = (changed (q ≫ p) V).hom ≫ q ≫ p :=
    by rw [between_proj,projTest_w]
  have h := root_comp n p q _ (projTest_w p V) _ (between_w p q V) he z
  simpa only [between_proj] using h

theorem toChanged_fst (i : V.left ⟶ T.left) (hi : i ≫ T.hom = V.hom ≫ p) :
    (toChanged p i hi).left ≫ projTest p T = i := pullback.lift_fst ..

theorem factor_two (i : V.left ⟶ T.left) (hi : i ≫ T.hom = V.hom ≫ p)
    (j : S.left ⟶ V.left) (hj : j ≫ V.hom = S.hom ≫ q)
    (hji : (j ≫ i) ≫ T.hom = S.hom ≫ q ≫ p) :
    j ≫ (toChanged p i hi).left = (toChanged (q ≫ p) (j ≫ i) hji).left ≫ between p q T := by
  apply pullback.hom_ext
  · change _ ≫ projTest p T = _ ≫ projTest p T
    rw [Category.assoc,Category.assoc,between_proj,toChanged_fst,toChanged_fst]
  · change _ ≫ (changed p T).hom = _ ≫ (changed p T).hom
    rw [Category.assoc,Category.assoc,MorphismProperty.Over.w,between_w,
      ← Category.assoc,MorphismProperty.Over.w,hj]

theorem root_restrict (i : V.left ⟶ T.left) (hi : i ≫ T.hom = V.hom ≫ p)
    (x : Sec (two (rootsOfUnity X n)) T) :
    (rootsMap n p i hi).second x =
      res _ (toChanged p i hi) ((usual n p T).second x) := by
  have H := (rootsSquare n p i hi _ (projTest_w p T) (𝟙 T) (toChanged p i hi)
    (by rw [toChanged_fst]; exact Category.comp_id _)).second x
  rwa [res_id] at H

theorem root_composition (i : V.left ⟶ T.left) (hi : i ≫ T.hom = V.hom ≫ p)
    (j : S.left ⟶ V.left) (hj : j ≫ V.hom = S.hom ≫ q)
    (hji : (j ≫ i) ≫ T.hom = S.hom ≫ q ≫ p)
    (x : Sec (two (rootsOfUnity X n)) T) :
    Lifts (rootsOfUnity Z' n) ((rootsMap n q j hj).second ((rootsMap n p i hi).second x) -
      (rootsMap n (q ≫ p) (j ≫ i) hji).second x) := by
  rw [root_restrict n p,root_restrict n (q ≫ p),
    (rootsSquare n q j hj _ (between_w p q T) _ _ (factor_two p q i hi j hj hji)).second,
    ← map_sub]
  exact (compare_two_steps n p q x).restrict _

abbrev toGeometric (i : Y ⟶ T.left) (hi : i ≫ T.hom = p) :=
  rootsMap n p (V := Brauer.topTest Y) i (hi.trans (Category.id_comp _).symm)

abbrev geometricClass (i : Y ⟶ T.left) (hi : i ≫ T.hom = p)
    (x : Sec (two (rootsOfUnity X n)) T) :=
  cohom _ ((toGeometric n p i hi).second x)

theorem geometric_natural (i : Y ⟶ T.left) (hi : i ≫ T.hom = p)
    (x : Sec (two (rootsOfUnity X n)) T) (r : Z' ⟶ X) (j : Z' ⟶ T.left)
    (hj : j ≫ T.hom = r) (e : q ≫ i = j) :
    rootsPullback q n 2 (geometricClass n p i hi x) = geometricClass n r j hj x := by
  subst j
  have er : r = q ≫ p := by rw [← hj,Category.assoc,hi]
  subst er
  rw [geometricClass,← roots_cohom]
  apply cohom_eq.mpr
  exact root_composition n p q _ (hi.trans (Category.id_comp _).symm)
    (S := Brauer.topTest Z') (V := Brauer.topTest Y) q
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (hj.trans (Category.id_comp _).symm) x

theorem geometric_res (i : Y ⟶ T.left) (hi : i ≫ T.hom = p)
    (j : Y ⟶ U.left) (hj : j ≫ U.hom = p) (a : T ⟶ U)
    (e : i ≫ a.left = j) (x : Sec (two (rootsOfUnity X n)) U) :
    geometricClass n p i hi (res _ a x) = geometricClass n p j hj x := by
  have H := (rootsSquare n p i (hi.trans (Category.id_comp _).symm) j
    (hj.trans (Category.id_comp _).symm) a (𝟙 (Brauer.topTest Y))
    (e.trans (Category.id_comp _).symm)).second x
  rw [res_id] at H
  exact congrArg (cohom _) H

theorem geometric_square (i : V.left ⟶ T.left) (hi : i ≫ T.hom = V.hom ≫ p)
    (j : Z' ⟶ V.left) (hj : j ≫ V.hom = q)
    (r : Z' ⟶ X) (k : Z' ⟶ T.left) (hk : k ≫ T.hom = r)
    (e : j ≫ i = k) (x : Sec (two (rootsOfUnity X n)) T) :
    geometricClass n q j hj ((rootsMap n p i hi).second x) = geometricClass n r k hk x := by
  subst k
  have er : r = q ≫ p := by rw [← hk,Category.assoc,hi,← Category.assoc,hj]
  subst er
  apply cohom_eq.mpr
  exact root_composition n p q i hi (S := Brauer.topTest Z') j
    (hj.trans (Category.id_comp _).symm) (hk.trans (Category.id_comp _).symm) x

end
end ConjectureE.SheafLift
