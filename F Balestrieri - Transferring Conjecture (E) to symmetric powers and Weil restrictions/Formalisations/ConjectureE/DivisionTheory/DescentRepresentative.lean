import ConjectureE.DivisionTheory.DescentTrivial

/-! # Spreading first Kummer classes from a geometric fibre -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.DivisionTheory
open SheafLift Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {k : Type} [Field k] {X Y : Scheme.{0}} {p : X ⟶ space k} {i : Y ⟶ X}
    {E F : Level k} {n : ℕ}
local notation "μ" => KummerSequence.rootsOfUnity
open SheafLift.Spread SheafLift.Spread.Link SheafLift.RootTrace
attribute [local instance] inverse_additive inverse_left
variable {Ω : Type} [Field Ω] {S : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ space Ω}
    {η : space Ω ⟶ S} {U : X.Etale} {D : Y.Etale} {a : Link i D U}
variable {U₁ : X.Etale} {D₁ : Y.Etale} {b : Link i D₁ U₁}
    {s t : U₁ ⟶ U} {f g : D₁ ⟶ D}
def OneModel (h : IsPullback i q p η) (x : Sheaf.H.{0} (μ Y n) 1) : Prop :=
  ∃ (F : Stage η) (z : Sheaf.H.{0} (μ (pullback p F.down) n) 1),
    rootsPullback (liftPoint h F) n 1 z = x

theorem OneModel.trans {h : IsPullback i q p η} {x : Sheaf.H.{0} (μ Y n) 1} (F : Stage η)
    (hx : OneModel (liftPoint_cart h F) x) : OneModel h x := by
  obtain ⟨G,y,hy⟩ := hx
  let v := (transition_cart (p := p) F G).isoPullback.hom
  have he : liftPoint h (F.comp G) ≫ v = liftPoint (liftPoint_cart h F) G := by
    apply pullback.hom_ext
    · rw [Category.assoc,show v ≫ pullback.fst (pullback.snd p F.down) G.down =
        Spread.transition p F G from IsPullback.isoPullback_hom_fst _,liftPoint_transition,liftPoint_fst]
    · rw [Category.assoc,show v ≫ pullback.snd (pullback.snd p F.down) G.down =
        pullback.snd p (F.comp G).down from IsPullback.isoPullback_hom_snd _,
        liftPoint_snd,liftPoint_snd]
      rfl
  exact ⟨F.comp G,rootsPullback v n 1 y,by
    rw [← AddMonoidHom.comp_apply,← rootsPullback_comp,he,hy]⟩

theorem written_model [IsAffine S] [Flat p] [IsAffine U₁.left]
    [Surjective U.hom] [Surjective (pair s t).left]
    [Surjective D.hom] [Surjective (pair f g).left] {x : global (nextObj (μ Y n))}
    {d : Sec (μ Y n) D₁} (h : IsPullback i q p η)
    (ha : a.Cartesian) (hb : b.Cartesian) (hs : Rel b a s f) (ht : Rel b a t g)
    (hn : 0 < n) (H : Written f g x d) :
    OneModel h (first (Brauer.topTest Y) n x) := by
  obtain ⟨F,z,hz⟩ := b.coefficient h hb hn d
  haveI := change_cover (lower p F) U
  haveI := change_pair (lower p F) s t
  have hc : Edges.Cocycle (changeMap (lower p F) s) (changeMap (lower p F) t)
      (atTest (Injective.ι (μ _ n)) _ z) := by
    apply detect_cocycle (liftPoint_cart h F) (extend_cart ha h F) (extend_cart hb h F)
      (hs.extend h F) (ht.extend h F)
    · rw [step_zero]
      intro V u v w _ _ _
      rw [map_zero,map_zero,map_zero,zero_add]
    obtain ⟨y,_,hy⟩ := H
    rw [((b.extend h F).on n).inc,hz,hy]
    exact Edges.differential _ _ _
  obtain ⟨w,hw⟩ := written_of_cocycle z hc
  have he := hw.move (hs.extend h F) (ht.extend h F)
  rw [hz] at he
  exact ⟨F,first (Brauer.topTest _) n w,
    (first_global _ _).symm.trans (he.unique H)⟩

theorem representative_one [IsAffine S] [IsLocallyNoetherian S] [IsSeparated p]
    [Flat p] [LocallyOfFiniteType p] [QuasiCompact p] (h : IsPullback i q p η)
    (hn : 0 < n) (x : Sheaf.H.{0} (μ Y n) 1) :
    ∃ (F : Stage η) (z : Sheaf.H.{0} (μ (pullback p F.down) n) 1),
      rootsPullback (liftPoint h F) n 1 z = x := by
  obtain ⟨z,rfl⟩ := first_onto (Brauer.topTest Y) n x
  haveI := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨U,hU,hs,_⟩ := vertex_data (0 : global (two (μ X n)))
  haveI : IsAffineHom η := isAffineHom_of_isAffine _
  haveI : IsAffineHom i := MorphismProperty.of_isPullback (P := @IsAffineHom) h.flip inferInstance
  let c := canonical i U
  haveI : IsAffine (changed i U).left := c.affine (canonical_cart ..)
  obtain ⟨D,t,y,hD,_,ht,hy⟩ := sheafEpi_singleAffineCover (proj (μ Y n)) (onTest z (changed i U))
  rw [onTest_res] at hy
  obtain ⟨F,V,hV,r,hr,b,hb,_⟩ := model h c (canonical_cart ..) t
  haveI := LocallyOfFiniteType.isLocallyNoetherian F.down
  haveI := change_cover (lower p F) U
  haveI := change_cover i U
  haveI : Surjective V.hom := by
    rw [← MorphismProperty.Over.w r]
    infer_instance
  haveI : Surjective D.hom := by
    rw [← MorphismProperty.Over.w t]
    infer_instance
  haveI := standard_pairs V
  haveI := standard_pairs D
  haveI := affine_pairs (pullback.snd p F.down) V
  obtain ⟨d,hd⟩ := written (left D) (right D) z y hy
  exact OneModel.trans F (written_model (liftPoint_cart h F) hb (pairs_cart hb)
    b.pairs_left b.pairs_right hn hd)

end
end ConjectureE.DivisionTheory
