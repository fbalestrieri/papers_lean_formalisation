import ConjectureE.SheafLift.ChartRefinement
import ConjectureE.SheafLift.FiniteRoots
import ConjectureE.SheafLift.FiniteCochains

/-! # Realizing a geometric primitive at a finite level -/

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

variable {X : Scheme.{0}} {A : Ab X} {U T : X.Etale}

theorem descend_pair (l : U ⟶ T) [Surjective l.left] (x : Sec A U)
    (h : res A (pullback.fst l l) x = res A (pullback.snd l l) x) :
    ∃ b, res A l b = x := by
  apply descend l x
  intro V a b he
  have H := congrArg (res A (pullback.lift a b he)) h
  rwa [res_comp,res_comp,pullback.lift_fst,pullback.lift_snd] at H

theorem affine_step [CompactSpace T.left] (x : Sec (one A) T)
    (hx : atTest (last A) _ x = 0) :
    ∃ (V : X.Etale) (l : V ⟶ T) (_ : IsAffine V.left) (_ : Surjective l.left)
      (w : Sec (mid A) V), atTest (step A) _ w = res (one A) l x := by
  obtain ⟨v,hv⟩ := exact_at (nextObj A) _ x hx
  obtain ⟨V,l,w,hV,_,hl,hw⟩ := sheafEpi_singleAffineCover (proj A) v
  change atTest (proj A) _ w = res (nextObj A) l v at hw
  exact ⟨V,l,hV,hl,w,by rw [step_apply,hw,natural,hv]⟩

variable {k : Type} [Field k] {p : X ⟶ space k} {E F : Level k}
    {C D : ChartAt p E} {n : ℕ}

namespace ChartAt
abbrev mu (X : Scheme.{0}) (n : ℕ) := rootsOfUnity X n

theorem glue_step (a : Arrow D C) [Surjective a.high.left]
    (x : Sec (one (mu X n)) C.T) (v : Sec (mid (mu _ n)) C.V)
    (w : Sec (mid (mu X n)) D.T)
    (hw : atTest (step (mu X n)) _ w = res _ a.low x)
    (he : (D.map n).zero w = res _ a.high v) :
    ∃ t, atTest (step (mu X n)) _ t = x ∧ (C.map n).zero t = v := by
  haveI := a.surj
  have h : res _ (left a a).low w = res _ (right a a).low w := by
    apply ((product a a).map n).joint_injective ((product a a).injective n)
    · rw [natural,natural,hw,res_comp,res_comp,product_low]
    · rw [((left a a).square n).zero,((right a a).square n).zero,he,res_comp,res_comp,product_high]
  obtain ⟨t,ht⟩ := descend_pair a.low w h
  exact ⟨t,res_injective _ a.low (by rw [← natural,ht,hw]),
    res_injective _ a.high (by rw [← (a.square n).zero,ht,he])⟩

theorem correct [CharZero k] [IsAffine D.T.left] (hn : 0 < n)
    (w : Sec (mid (mu X n)) D.T) (b : Sec (mid (mu _ n)) D.V)
    (e : atTest (step (mu _ n)) _ b = (D.map n).first (atTest (step (mu X n)) _ w)) :
    ∃ (F : Level k) (h : E ≤ F) (z : Sec (mid (mu X n)) (D.up h).T),
      atTest (step (mu X n)) _ z = res _ (D.back h) (atTest (step (mu X n)) _ w) ∧
        ((D.up h).map n).zero z = b := by
  obtain ⟨x,hx⟩ := step_exact (mu _ n) (b - (D.map n).zero w)
    (by rw [map_sub,e,(D.map n).step_comm,sub_self])
  obtain ⟨F,h,y,hy⟩ := D.finite_root hn x
  let l : (D.up h).T ⟶ D.T := D.back h
  refine ⟨F,h,(atTest (Injective.ι (mu X n)) _ y : Sec (mid (mu X n)) (D.up h).T) + res _ l w,?_,?_⟩
  · rw [map_add,step_zero,zero_add,natural]; rfl
  · rw [map_add,((D.up h).map n).inc,hy]
    have he : ((D.up h).map n).zero (res _ l w) = (D.map n).zero w :=
      ((D.up_square h n).zero w).trans (res_id _ _)
    rw [he]
    exact (congrArg (· + (D.map n).zero w) hx).trans (sub_add_cancel _ _)

theorem transfer [CharZero k] [CompactSpace C.T.left] (hn : 0 < n)
    (x : Sec (one (mu X n)) C.T) (hx : atTest (last (mu X n)) _ x = 0)
    (b : Sec (mid (mu _ n)) C.V) (hb : atTest (step (mu _ n)) _ b = (C.map n).first x) :
    ∃ (F : Level k) (h : E ≤ F) (z : Sec (mid (mu X n)) (C.up h).T),
      atTest (step (mu X n)) _ z = res _ (C.back h) x ∧ ((C.up h).map n).zero z = b := by
  obtain ⟨U,l,hU,hl,w,hw⟩ := affine_step x hx
  let D := above (l ≫ C.proj)
  let a : Arrow D C := aboveArrow (l ≫ C.proj) l rfl
  haveI : IsAffine D.T.left := hU
  haveI : Surjective a.low.left := hl
  have h : atTest (step (mu X n)) D.T w = res _ a.low x := hw
  obtain ⟨F,u,z,hz,he⟩ := correct (D := D) hn w (res _ a.high b)
    (by rw [natural,hb,h,(a.square n).first])
  haveI : Surjective (a.up u).high.left := a.surj_high
  refine ⟨F,u,glue_step (a.up u) (res _ (C.back u) x) b z ?_ he⟩
  rw [hz,h,res_comp]
  exact ((congrArg (fun m => res (one (mu X n)) m x) (a.up_back u)).symm.trans
    (res_comp (one (mu X n)) (a.up u).low (C.back u) x).symm)

theorem base_proj (p : X ⟶ space k) (E : Level k) :
    (base p E).proj = 𝟙 (baseTest p E) := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · exact (MorphismProperty.Over.w _).trans (Category.id_comp _).symm
  · exact (base p E).proj_snd.trans (Category.id_comp _).symm

theorem compact_base (p' : X ⟶ space k) [QuasiCompact p'] (E : Level k) :
    CompactSpace (baseTest p' E).left :=
  QuasiCompact.compactSpace_of_compactSpace (pullback.snd p' (fieldExtensionMap E))

theorem first_dies [CharZero k] [QuasiCompact p] (hn : 0 < n)
    (H : Subsingleton (Sheaf.H.{0} (mu (geometricSpace p) n) 1)) :
    FirstDies p n := by
  intro E y hy
  let C := base p E
  haveI : CompactSpace C.T.left := compact_base p E
  obtain ⟨b,hb⟩ := vanishing_first H ((C.map n).first y)
    (((C.map n).last_comm y).symm.trans ((congrArg (C.map n).second hy).trans (map_zero _)))
  obtain ⟨F,h,z,hz,_⟩ := transfer (C := C) hn y hy b hb
  have he : down p h ≫ C.proj = 𝟙 _ ≫ down p h := by
    rw [base_proj,Category.comp_id,Category.id_comp]
  let l := pullback.lift (down p h) (𝟙 (baseTest p F)) he
  refine ⟨F,h,res _ l z,?_⟩
  rw [natural]
  refine (congrArg (res (one (mu X n)) l) hz).trans ?_
  rw [res_comp]
  exact congrArg (fun m => res (one (mu X n)) m y) (show l ≫ C.back h = down p h from pullback.lift_fst ..)

end ChartAt

end
end ConjectureE.SheafLift
