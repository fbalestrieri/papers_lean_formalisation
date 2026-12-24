import ConjectureE.SheafLift.LiftTransitions

/-! # Gluing a finite étale cover equipped with a lift -/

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

variable {X : Scheme.{0}} {A : Ab X}

namespace LocalModels

variable (z : global (nextObj A)) (h : LocalModels z)

abbrev toBase := (data z h).toBase
abbrev chart (i : Index z) : (model z i).T.left ⟶ (data z h).glued := colimit.ι (data z h).functor i

theorem square (i : Index z) :
    IsPullback (chart z h i) (model z i).l.left (toBase z h) i.val.ι :=
  ((data z h).isPullback_natTrans_ι_toBase i).flip

theorem isFinite : IsFinite (toBase z h) := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsFinite) (atlas z h)).mpr
  intro i
  change IsFinite (pullback.snd (toBase z h) (i : Index z).val.ι)
  rw [← (square z h i).isoPullback_inv_snd]
  infer_instance

theorem etale : Etale (toBase z h) := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @Etale) (atlas z h)).mpr
  intro i
  change Etale (pullback.snd (toBase z h) (i : Index z).val.ι)
  rw [← (square z h i).isoPullback_inv_snd]
  haveI := etale_arrow (model z i).l
  infer_instance

theorem surjective : Surjective (toBase z h) := by
  constructor
  intro t
  obtain ⟨O,ht,hO⟩ := h t
  let i : Index z := ⟨O,hO⟩
  let y : (openTest i.val).left := ⟨t,ht⟩
  obtain ⟨x,hx⟩ := (model z i).l.left.surjective y
  exact ⟨chart z h i x,(congrArg (fun m => m x) (square z h i).w).trans (congrArg O.ι hx)⟩

def total : X.Etale := MorphismProperty.Over.mk ⊤ (toBase z h) (etale z h)
def inc (i : Index z) : (model z i).T ⟶ total z h :=
  MorphismProperty.Over.homMk (chart z h i)
    ((square z h i).w.trans (MorphismProperty.Over.w (model z i).l))

theorem inc_open (i : Index z) : IsOpenImmersion (inc z h i).left :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (square z h i).flip inferInstance

theorem inc_over (i : Index z) : Set.range (inc z h i).left = (total z h).hom ⁻¹' (i.val : Set X) := by
  rw [← i.val.range_ι]
  exact ((data z h).preimage_toBase_eq_range_ι i).symm

theorem inc_covers : Covers (inc z h) := by
  intro x
  obtain ⟨O,hx,hO⟩ := h ((total z h).hom x)
  exact ⟨⟨O,hO⟩,by rw [inc_over]; exact hx⟩

theorem inc_comp {i j : Index z} (e : i ≤ j) :
    arrow z e ≫ inc z h j = inc z h i :=
  MorphismProperty.Over.Hom.ext (colimit.w (data z h).functor (homOfLE e))

theorem compare {i j : Index z} {U : X.Etale} (a : U ⟶ (model z i).T) (b : U ⟶ (model z j).T)
    (e : a ≫ inc z h i = b ≫ inc z h j) :
    res _ a (model z i).x = res _ b (model z j).x := by
  let k := overlap z i j
  have ki : k ≤ i := show i.val ⊓ j.val ≤ i.val from inf_le_left
  have kj : k ≤ j := show i.val ⊓ j.val ≤ j.val from inf_le_right
  haveI := inc_open z h k
  have hr : Set.range (a ≫ inc z h i).left ⊆ Set.range (inc z h k).left := by
    have H₁ : Set.range (a ≫ inc z h i).left ⊆ Set.range (inc z h i).left :=
      Set.range_comp_subset_range a.left (inc z h i).left
    have H₂ : Set.range (a ≫ inc z h i).left ⊆ Set.range (inc z h j).left := by
      rw [e]; exact Set.range_comp_subset_range b.left (inc z h j).left
    rw [inc_over] at H₁ H₂ ⊢
    exact fun _ hx => ⟨H₁ hx,H₂ hx⟩
  obtain ⟨c,hc⟩ := open_lift _ _ hr
  have eq {s : Index z} (hs : k ≤ s) (d : U ⟶ (model z s).T) (hd : c ≫ inc z h k = d ≫ inc z h s) :
      res _ d (model z s).x = res _ c (model z k).x := by
    haveI := inc_open z h s
    have H : c ≫ arrow z hs = d := by
      apply MorphismProperty.Over.Hom.ext
      apply (cancel_mono (inc z h s).left).mp
      exact congrArg (fun m => m.left) (show (c ≫ arrow z hs) ≫ inc z h s = d ≫ inc z h s by
        rw [Category.assoc,inc_comp,hd])
    rw [← H,← res_comp,arrow,LiftModel.trans_x]
  exact (eq ki a hc).trans (eq kj b (hc.trans e)).symm

theorem global_cover (h : LocalModels z) :
    ∃ (T : X.Etale) (_ : IsFinite T.hom) (_ : Surjective T.hom) (x : Sec (mid A) T),
      atTest (proj A) _ x = onTest z T := by
  obtain ⟨x,hx⟩ := glue_cover (inc z h) (inc_covers z h) (fun i => (model z i).x)
    (fun _ _ _ a b e => compare z h a b e)
  refine ⟨total z h,isFinite z h,surjective z h,x,eq_cover (inc z h) (inc_covers z h) ?_⟩
  intro i
  rw [← natural,hx,(model z i).eq,onTest_res]

end LocalModels

end
end ConjectureE.SheafLift
