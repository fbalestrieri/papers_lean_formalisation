import ConjectureE.SheafLift.AlignedSections

/-! # Gluing normalized first cohomology representatives along the affine line -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry ConjectureEGeometry.EtaleBrauer
open ConjectureEGeometry ConjectureEGeometry.KummerSequence ConjectureEGeometry.ZeroCycles
namespace ConjectureE.SheafLift.Pic
open Infinitesimal
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 1350000
set_option maxRecDepth 3500

variable {X Y S T : Scheme.{0}} {U V W : X.Etale}
local notation "G" => multiplicativeGroup
attribute [local instance] inverse_additive inverse_left

open Family
variable {k : Type} [Field k] {p : Y ⟶ space k}
  {f : X ⟶ Y} {q : X ⟶ line k} {s : Y ⟶ X}

theorem Cylinder.inter (hu : Cylinder f U) (hv : Cylinder f V) :
    Cylinder f (pullback (toTop U) (toTop V)) := by
  let a := toTop U
  let b := toTop V
  let i := pullback.fst a b
  let j := pullback.snd a b
  haveI : IsOpenImmersion b.left := hv.1
  haveI : IsOpenImmersion i.left := MorphismProperty.of_isPullback (left_square a b).flip
    (show IsOpenImmersion b.left from inferInstance)
  haveI := hu.1
  constructor
  · rw [← MorphismProperty.Over.w i]
    infer_instance
  intro x y he hx
  obtain ⟨z,rfl⟩ := hx
  obtain ⟨u,eu⟩ := hu.2 _ _ he ⟨i.left z,
    congrArg (fun m : (pullback a b).left ⟶ X => m z) (MorphismProperty.Over.w i)⟩
  obtain ⟨v,ev⟩ := hv.2 _ _ he ⟨j.left z,
    congrArg (fun m : (pullback a b).left ⟶ X => m z) (MorphismProperty.Over.w j)⟩
  obtain ⟨w,hw,_⟩ := Scheme.exists_preimage_of_isPullback (left_square a b) u v (eu.trans ev.symm)
  refine ⟨w,?_⟩
  rw [← MorphismProperty.Over.w i,Scheme.Hom.comp_apply]
  exact (congrArg U.hom hw).trans eu

theorem covered [CharZero k] [Smooth p] (sq : IsPullback q f (lineBase k) p)
    (z : Rep X) (x : X) :
    ∃ U : X.Etale, Cylinder f U ∧ x ∈ Set.range (toTop U).left ∧ Trivial z U := by
  obtain ⟨D,j,hj,hx,h⟩ := cylinder_near p sq (cls z) (f x)
  let a := pullback.fst f j
  let U : X.Etale := MorphismProperty.Over.mk ⊤ a (inferInstance : Etale a)
  have hc : Cylinder f U := by
    refine ⟨inferInstanceAs (IsOpenImmersion a),fun x y e => ?_⟩
    change x ∈ Set.range (pullback.fst f j) → y ∈ Set.range (pullback.fst f j)
    rw [Scheme.Pullback.range_fst,Set.mem_preimage,Set.mem_preimage,e]
    exact id
  haveI : Mono U.hom := inferInstanceAs (Mono a)
  refine ⟨U,hc,?_,trivial_of_zero (h _ a (pullback.snd f j) pullback.condition)⟩
  change x ∈ Set.range (pullback.fst f j)
  rw [Scheme.Pullback.range_fst]
  exact hx

theorem section_inj [CharZero k] [Smooth p] [IsIntegral Y]
    (sq : IsPullback q f (lineBase k) p) (hs : s ≫ f = 𝟙 Y) :
    Function.Injective (cohomologicalPullback s 1) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  obtain ⟨z,rfl⟩ := onto c
  rw [pull_cls,cls_zero] at hc
  obtain ⟨v,hv⟩ := hc
  choose D hD hcov h using covered sq z
  have cov : Covers (fun x => toTop (D x)) := fun x => ⟨x,hcov x⟩
  choose y hy using fun x => (hD x).align hs hv (h x)
  obtain ⟨a,ha⟩ := glue_cover _ cov y (by
    intro W i j l r e
    let u := toTop (D i)
    let w := toTop (D j)
    have E := ((hD i).inter (hD j)).unique sq hs
      ((hy i).res (pullback.fst u w)) ((hy j).res (pullback.snd u w))
    have L := congrArg (res (mid (G X)) (pullback.lift l r e)) E
    rwa [res_comp,res_comp,pullback.lift_fst,pullback.lift_snd] at L)
  apply (cls_zero z).mpr
  refine ⟨a,eq_cover _ cov fun i => ?_⟩
  rw [← natural,ha,(hy i).1,res_value]

theorem line_picard [CharZero k] [Smooth p] [IsIntegral Y]
    (sq : IsPullback q f (lineBase k) p) :
    Function.Surjective (cohomologicalPullback f 1) := by
  let s := sq.lift (p ≫ atMap (0 : k)) (𝟙 Y)
    (by rw [Category.assoc,at_base,Category.comp_id,Category.id_comp])
  have hs : s ≫ f = 𝟙 Y := sq.lift_snd ..
  intro c
  refine ⟨cohomologicalPullback s 1 c,section_inj sq hs ?_⟩
  rw [← cohomologicalPullback_comp,hs,cohomologicalPullback_id]

end
end ConjectureE.SheafLift.Pic
