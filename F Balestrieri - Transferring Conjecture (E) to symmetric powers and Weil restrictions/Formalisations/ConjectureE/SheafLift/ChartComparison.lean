import ConjectureE.SheafLift.ChartProducts

/-! # Comparison of a chart with any model over a larger field -/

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

variable {k : Type} [Field k] {X : Scheme.{0}} {p : X ⟶ space k} {E F L : Level k}

namespace ChartAt
variable {C D : ChartAt p E} {R : ChartAt p F}

theorem higher (C : ChartAt p E) (h : E ≤ F) (l : F ≤ L) :
    ∃ f : (C.up (h.trans l)).T.left ⟶ (C.up h).T.left,
      (C.up (h.trans l)).g ≫ f = (C.up h).g := by
  let u := C.back (h.trans l)
  let v := C.projUp (h.trans l)
  have he : u ≫ C.proj = (v ≫ down p l) ≫ down p h := by
    rw [Category.assoc,down_comp]
    exact pullback.condition
  let t := pullback.lift u (v ≫ down p l) he
  refine ⟨t.left,?_⟩
  have e₁ : t.left ≫ (C.back h).left = u.left :=
    congrArg (fun m => m.left) (pullback.lift_fst u (v ≫ down p l) he)
  have e₂ : t.left ≫ (C.projUp h).left = v.left ≫ (down p l).left :=
    congrArg (fun m => m.left) (pullback.lift_snd u (v ≫ down p l) he)
  change C.extendMap (h.trans l) ≫ t.left = C.extendMap h
  apply (left_square C.proj (down p h)).hom_ext
  · change _ ≫ (C.back h).left = _ ≫ (C.back h).left
    rw [Category.assoc,e₁,extend_back]
    exact (C.extend_back h).symm
  · change _ ≫ (C.projUp h).left = _ ≫ (C.projUp h).left
    rw [Category.assoc,e₂,extend_proj,← Category.assoc,show C.extendMap (h.trans l) ≫ v.left =
      _ from C.extend_proj _,Category.assoc,down_level]

theorem enlarge_cart (C : ChartAt p E) (h : E ≤ F) :
    IsPullback (C.back h).left (C.up h).a C.a (descendSpec h) := by
  have H := (left_square C.proj (down p h)).paste_vert (scalarMap_square p (embedding h))
  rw [C.proj_snd] at H
  exact H

theorem affine_refine [CharZero k] [LocallyOfFiniteType p] (C : ChartAt p E) [IsAffine C.T.left]
    {V : (geometricSpace p).Etale} [IsAffine V.left] (u : V ⟶ C.V) :
    ∃ (F : Level k) (h : E ≤ F) (R : ChartAt p F) (_ : IsAffine R.T.left)
      (a : Arrow R (C.up h)) (e : R.V ⟶ V), IsIso e ∧ a.high = e ≫ u := by
  haveI : LocallyOfFiniteType (V.hom ≫ geometricStructure p) := by
    haveI : LocallyOfFiniteType (geometricStructure p) :=
      inferInstanceAs (LocallyOfFiniteType (pullback.snd p (fieldExtensionMap (AlgebraicClosure k))))
    infer_instance
  obtain ⟨F,h,B,j,b,r,pb,hj,hr⟩ :=
    spread_affine (S := C.T.left) (T := V.left) C.a (V.hom ≫ geometricStructure p) (u.left ≫ C.g)
      (by rw [Category.assoc,C.cart.w,← Category.assoc u.left,← Category.assoc u.left,
        MorphismProperty.Over.w])
  let sq := C.enlarge_cart h
  let l := sq.lift r b hr
  have e₁ : l ≫ (C.back h).left = r := sq.lift_fst ..
  have e₂ : l ≫ (C.up h).a = b := sq.lift_snd ..
  have e : j ≫ l = u.left ≫ (C.up h).g := by
    apply sq.hom_ext
    · rw [Category.assoc,e₁,Category.assoc,hj]
      exact congrArg (u.left ≫ ·) (C.extend_back h).symm
    · rw [Category.assoc,e₂,pb.w,Category.assoc u.left,(C.up h).cart.w]
      change _ = u.left ≫ (C.V.hom ≫ _) ≫ _
      rw [← Category.assoc,← Category.assoc,MorphismProperty.Over.w]
  have hu : u.left ≫ (C.up h).V.hom = V.hom := MorphismProperty.Over.w u
  have sq' : IsPullback j u.left l (C.up h).g := by
    apply IsPullback.of_bot _ e (C.up h).cart
    rw [← Category.assoc,hu,e₂]
    exact pb
  haveI : Etale l :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @Etale)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) sq'.flip
      ⟨⟨inferInstance,inferInstance⟩,inferInstance⟩ (etale_arrow u)
  let T := MorphismProperty.Over.mk ⊤ (l ≫ (C.up h).T.hom)
    (inferInstance : Etale (l ≫ (C.up h).T.hom))
  let t : T ⟶ (C.up h).T := MorphismProperty.Over.homMk l rfl
  have hc : IsPullback j V.hom (t ≫ (C.up h).proj).left (toLevel p F) := by
    have H := sq'.paste_vert (C.up h).level_cart
    rw [hu] at H
    exact H
  let D := fromArrow (V := V) (t ≫ (C.up h).proj) j hc
  let a : Arrow D (C.up h) := ⟨t,u,(from_proj (V := V) (t ≫ (C.up h).proj) j hc).symm,e⟩
  exact ⟨F,h,D,inferInstanceAs (IsAffine (Spec B)),a,𝟙 V,⟨𝟙 V,Category.id_comp _,Category.id_comp _⟩,(Category.id_comp u).symm⟩

end ChartAt

end
end ConjectureE.SheafLift
