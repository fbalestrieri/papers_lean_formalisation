import ConjectureE.SheafLift.GlobalLiftModel

/-! # Representability of the torsor of lifts on the entire scheme -/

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

namespace LocalModels
variable {X : Scheme.{0}} {A : Ab X} {U : X.Etale}
    (z : global (nextObj A)) (h : LocalModels z)

abbrev piece (U : X.Etale) (i : Index z) : U.left.Opens := U.hom ⁻¹ᵁ i.val

def parts (U : X.Etale) (i : Index z) : X.Etale :=
  MorphismProperty.Over.mk ⊤ ((piece z U i).ι ≫ U.hom) (by haveI := U.prop; infer_instance)

def intoTest (U : X.Etale) (i : Index z) : parts z U i ⟶ U :=
  MorphismProperty.Over.homMk (piece z U i).ι rfl

include h in
theorem parts_cover (U : X.Etale) : Covers (intoTest z U) := by
  intro u
  obtain ⟨O,ht,hO⟩ := h (U.hom u)
  exact ⟨⟨O,hO⟩,⟨u,ht⟩,rfl⟩

def partCover (h : LocalModels z) (U : X.Etale) : U.left.OpenCover where
  I₀ := Index z
  X i := (parts z U i).left
  f i := (intoTest z U i).left
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨parts_cover z h U,fun i => inferInstanceAs (IsOpenImmersion (piece z U i).ι)⟩

theorem in_piece (a : U ⟶ total z h) (i : Index z) :
    ∃ c : parts z U i ⟶ (model z i).T, c ≫ inc z h i = intoTest z U i ≫ a := by
  haveI := inc_open z h i
  apply open_lift
  rw [inc_over]
  rintro _ ⟨w,rfl⟩
  change (a.left ≫ (total z h).hom) ((intoTest z U i).left w) ∈ (i.val : Set X)
  rw [MorphismProperty.Over.w]
  exact w.property

variable {x : Sec (mid A) (total z h)} (hx : ∀ i, res _ (inc z h i) x = (model z i).x)
include hx

theorem uniqueness (a b : U ⟶ total z h) (e : res _ a x = res _ b x) : a = b := by
  apply MorphismProperty.Over.Hom.ext
  apply (partCover z h U).hom_ext
  intro i
  obtain ⟨c,hc⟩ := in_piece z h a i
  obtain ⟨d,hd⟩ := in_piece z h b i
  have e' : c = d := by
    apply (model z i).hom_ext (over_open _ _)
    rw [← hx,res_comp,res_comp,hc,hd,← res_comp,← res_comp,e]
  exact congrArg (fun m => m.left) (hc.symm.trans (e' ▸ hd))

theorem local_rep (v : Sec (mid A) U) (hv : atTest (proj A) _ v = onTest z U)
    (i : Index z) : ∃ c : parts z U i ⟶ total z h, res _ c x = res _ (intoTest z U i) v := by
  have hr : Set.range (parts z U i).hom ⊆ Set.range i.val.ι := by
    rw [i.val.range_ι]
    rintro _ ⟨w,rfl⟩
    exact w.property
  let f : parts z U i ⟶ openTest i.val :=
    MorphismProperty.Over.homMk (IsOpenImmersion.lift _ _ hr) (IsOpenImmersion.lift_fac ..)
  obtain ⟨c,⟨_,hc⟩,_⟩ := (model z i).universal f (res _ (intoTest z U i) v)
    (by rw [natural,hv,onTest_res])
  exact ⟨c ≫ inc z h i,by rw [← res_comp,hx,hc]⟩

theorem represent (v : Sec (mid A) U) (hv : atTest (proj A) _ v = onTest z U) :
    ∃ c : U ⟶ total z h, res _ c x = v := by
  choose c hc using local_rep z h hx v hv
  let C := partCover z h U
  have agree (i j : Index z) :
      pullback.fst (intoTest z U i).left (intoTest z U j).left ≫ (c i).left =
        pullback.snd (intoTest z U i).left (intoTest z U j).left ≫ (c j).left := by
    have eq : pullback.fst (intoTest z U i) (intoTest z U j) ≫ c i =
        pullback.snd (intoTest z U i) (intoTest z U j) ≫ c j := by
      apply uniqueness z h hx
      rw [← res_comp,← res_comp,hc,hc,res_comp,res_comp,pullback.condition]
    let t := left_square (intoTest z U i) (intoTest z U j)
    apply (cancel_epi t.isoPullback.hom).mp
    rw [← Category.assoc,← Category.assoc,t.isoPullback_hom_fst,t.isoPullback_hom_snd]
    exact congrArg (fun m => m.left) eq
  let g := C.glueMorphisms (fun i => (c i).left) agree
  have hg (i : Index z) : (intoTest z U i).left ≫ g = (c i).left :=
    C.ι_glueMorphisms _ _ _
  have e : g ≫ (total z h).hom = U.hom := by
    apply C.hom_ext
    intro i
    change (intoTest z U i).left ≫ _ = (intoTest z U i).left ≫ _
    rw [← Category.assoc,hg,MorphismProperty.Over.w,MorphismProperty.Over.w]
  let a : U ⟶ total z h := MorphismProperty.Over.homMk g e
  refine ⟨a,eq_cover (intoTest z U) (parts_cover z h U) ?_⟩
  intro i
  have ha : intoTest z U i ≫ a = c i := MorphismProperty.Over.Hom.ext (hg i)
  rw [res_comp,ha,hc]

omit hx in
theorem global_model (h : LocalModels z) : Nonempty (LiftModel z (Brauer.topTest X)) := by
  obtain ⟨y,hy⟩ := glue_cover (inc z h) (inc_covers z h) (fun i => (model z i).x)
    (fun _ _ _ a b e => compare z h a b e)
  refine ⟨⟨total z h,toTop _,isFinite z h,surjective z h,y,?_,?_⟩⟩
  · apply eq_cover (inc z h) (inc_covers z h)
    intro i
    rw [← natural,hy,(model z i).eq,onTest_res]
  · intro V f v hv
    obtain ⟨a,ha⟩ := represent z h hy v hv
    exact ⟨a,⟨(Brauer.terminalTest _).hom_ext _ _,ha⟩,
      fun b hb => uniqueness z h hy b a (hb.2.trans ha.symm)⟩

end LocalModels

end
end ConjectureE.SheafLift
