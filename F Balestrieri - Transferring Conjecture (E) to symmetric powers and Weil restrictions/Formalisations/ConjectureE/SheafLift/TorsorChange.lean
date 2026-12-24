import ConjectureE.SheafLift.LocalUnits

/-! # Pulling étale torsors through an étale base change -/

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

variable {X Y S : Scheme.{0}} {T : X.Etale}
    {G : Type} [Group G] {r : G → (T ⟶ T)} {i : T ⟶ Brauer.topTest X}

/-- Freeness on étale tests implies freeness on every nonempty scheme,
since the diagonal of an étale map is an open immersion. -/
theorem Torsor.free_scheme (t : Torsor i r) [Nonempty S] (x : S ⟶ T.left) :
    Function.Injective (fun g => x ≫ (r g).left) := by
  intro g h e
  haveI : Etale T.hom := T.prop
  let d := pullback.diagonal T.hom
  have hg := MorphismProperty.Over.w (r g)
  have hh := MorphismProperty.Over.w (r h)
  let a := pullback.lift _ _ (hg.trans hh.symm)
  let b := pullback.fst a d
  let c := pullback.snd a d
  have hx : x ≫ a = (x ≫ (r g).left) ≫ d := by
    apply pullback.hom_ext <;>
      simp only [Category.assoc,a,d,pullback.lift_fst,pullback.lift_snd,
        pullback.diagonal_fst,pullback.diagonal_snd,Category.comp_id]
    exact e.symm
  let V : X.Etale := MorphismProperty.Over.mk ⊤ (b ≫ T.hom) (by infer_instance)
  let j : V ⟶ T := MorphismProperty.Over.homMk b rfl
  have hv : Nonempty V.left := Nonempty.map (pullback.lift _ _ hx) inferInstance
  apply t.free hv j g h
  apply MorphismProperty.Over.Hom.ext
  have eq : b ≫ a = c ≫ d := pullback.condition
  have h₁ := congrArg (· ≫ pullback.fst T.hom T.hom) eq
  have h₂ := congrArg (· ≫ pullback.snd T.hom T.hom) eq
  simp only [Category.assoc,a,d,pullback.lift_fst,pullback.lift_snd,
    pullback.diagonal_fst,pullback.diagonal_snd,Category.comp_id] at h₁ h₂
  exact h₁.trans h₂.symm

variable (f : Y ⟶ X)

theorem Torsor.change [Etale f] (t : Torsor i r) :
    Torsor (toTop ((etaleBaseChange f).obj T)) (fun g => (etaleBaseChange f).map (r g)) := by
  let F := etaleBaseChange f
  let p := pullback.fst T.hom f
  have act (g : G) : (F.map (r g)).left ≫ p = p ≫ (r g).left :=
    (etaleBaseChange_square f (r g)).w.symm
  haveI : Etale T.hom := T.prop
  haveI : Surjective T.hom := by
    have H := t.surj
    rw [(Brauer.terminalTest _).hom_ext i (toTop T)] at H
    exact H
  refine ⟨inferInstanceAs (Surjective (pullback.snd T.hom f)),?_,?_,fun _ => (Brauer.terminalTest _).hom_ext _ _,?_,?_⟩
  · rw [t.id,(etaleBaseChange f).map_id]
  · intro g h
    rw [t.mul,(etaleBaseChange f).map_comp]
  · intro V hV a g h he
    haveI := hV
    have H := congrArg (fun l => l.left ≫ p) he
    change (a.left ≫ (F.map (r g)).left) ≫ p = (a.left ≫ (F.map (r h)).left) ≫ p at H
    rw [Category.assoc,Category.assoc,act,act,← Category.assoc,← Category.assoc] at H
    exact t.free_scheme (a.left ≫ p) H
  intro V a b _ u
  let U : X.Etale := MorphismProperty.Over.mk ⊤ (V.hom ≫ f) (by haveI := V.prop; infer_instance)
  let forget (w : V ⟶ F.obj T) : U ⟶ T :=
    MorphismProperty.Over.homMk (w.left ≫ p) (by
      change (w.left ≫ pullback.fst T.hom f) ≫ T.hom = V.hom ≫ f
      rw [Category.assoc,pullback.condition,← Category.assoc]
      exact congrArg (· ≫ f) (MorphismProperty.Over.w w))
  obtain ⟨W,j,w,hw,g,he⟩ := t.trans (forget a) (forget b) ((Brauer.terminalTest _).hom_ext _ _) u
  haveI : Etale V.hom := V.prop
  haveI := etale_arrow j
  let W' : Y.Etale := MorphismProperty.Over.mk ⊤ (j.left ≫ V.hom) (by infer_instance)
  let j' : W' ⟶ V := MorphismProperty.Over.homMk j.left rfl
  refine ⟨W',j',w,hw,g,?_⟩
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · change (j.left ≫ a.left ≫ (F.map (r g)).left) ≫ p = (j.left ≫ b.left) ≫ p
    rw [Category.assoc,Category.assoc,act,Category.assoc j.left b.left,← Category.assoc a.left]
    exact congrArg (fun l => l.left) he
  · exact (MorphismProperty.Over.w (j' ≫ a ≫ F.map (r g))).trans
      (MorphismProperty.Over.w (j' ≫ b)).symm

end
end ConjectureE.SheafLift
